//! Reconstruction of eager and deferred annotations.

use super::structural_decompiler::{DecodeResult, StructuralDecompiler, fail, name, operand_text};
use crate::ast::ast_nodes::{ExprNode as Expr, ExpressionSource, StmtNode as Stmt};
use crate::core::py_bridge::PyBridge;
use crate::model::fail_fast_exception::FailFastException;
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::PythonValue as Value;

const ANNOTATION_SET: &str = "__conditional_annotations__";
const FUTURE_ANNOTATIONS: i32 = 0x0100_0000;

pub(super) struct Annotation {
    target: String,
    value: Box<Expr>,
}

impl StructuralDecompiler<'_> {
    pub(super) fn annotation_value(&self, value: Expr) -> DecodeResult<Expr> {
        self.source_annotation(value)?
            .ok_or_else(|| fail("expected a stringified annotation expression"))
    }

    fn source_annotation(&self, value: Expr) -> DecodeResult<Option<Expr>> {
        if self.code.flags & FUTURE_ANNOTATIONS == 0 {
            return Ok(Some(value));
        }
        let Expr::ConstantExpr {
            value: Some(Value::String(text)),
        } = value
        else {
            return Ok(None);
        };
        let matches = PyBridge::validate_expression(&self.code.python_version, &text, None)
            .map_err(|error| {
                FailFastException::new(
                    "invalid stringified annotation expression",
                    Some(Box::new(error)),
                )
            })?;
        Ok(matches.then_some(Expr::AnnotationSourceExpr {
            source: ExpressionSource(text),
        }))
    }

    pub(super) fn eager_annotation(
        &self,
        target: &Expr,
        value: &Expr,
        statements: &mut Vec<Stmt>,
    ) -> DecodeResult<Option<Stmt>> {
        let Some(annotation) = subscript_key(target, |expr| is_name(expr, "__annotations__"))
        else {
            return Ok(None);
        };
        if !self
            .instrs
            .iter()
            .any(|ins| ins.op_code == Op::SETUP_ANNOTATIONS)
        {
            return Ok(None);
        }
        let Some(value) = self.source_annotation(value.clone())? else {
            return Ok(None);
        };
        let annotation = Annotation {
            target: annotation.to_owned(),
            value: Box::new(value),
        };
        Ok(Some(annotation_after(statements, annotation)))
    }

    pub(super) fn defer_annotations(
        &mut self,
        target: &str,
        function: &Expr,
        statements: &mut Vec<Stmt>,
    ) -> bool {
        if self.version < (3, 14) || !matches!(target, "__annotate__" | "__annotate_func__") {
            return false;
        }
        let Expr::FunctionExpr { name, body, .. } = function else {
            return false;
        };
        if name != "__annotate__" {
            return false;
        }
        let Some(entries) = annotation_entries(body) else {
            return false;
        };
        if target == "__annotate__" && entries.iter().all(|(marker, _)| marker.is_some()) {
            self.deferred_annotations.extend(
                entries
                    .into_iter()
                    .filter_map(|(marker, annotation)| Some((marker?, annotation))),
            );
        } else if target == "__annotate_func__"
            && entries.iter().all(|(marker, _)| marker.is_none())
        {
            let mut cursor = 0;
            for (_, annotation) in entries {
                let position =
                    statements
                        .iter()
                        .enumerate()
                        .skip(cursor)
                        .find_map(|(index, stmt)| {
                            initializes(stmt, &annotation.target).then_some(index)
                        });
                if let Some(position) = position {
                    let value = take_initializer(statements.remove(position));
                    statements.insert(position, annotation_statement(annotation, value));
                    cursor = position + 1;
                } else {
                    statements.insert(cursor, annotation_statement(annotation, None));
                    cursor += 1;
                }
            }
        } else {
            return false;
        }
        true
    }

    pub(super) fn try_annotation_marker(
        &self,
        index: usize,
        end: usize,
        statements: &mut Vec<Stmt>,
    ) -> Option<usize> {
        let future_marker = self.version >= (3, 14)
            && self.code.flags & FUTURE_ANNOTATIONS != 0
            && self
                .code
                .cell_vars
                .iter()
                .any(|name| name == ANNOTATION_SET);
        if (!self.deferred_annotations.is_empty() || future_marker)
            && index + 1 < end
            && self.op(index) == Some(Op::BUILD_SET)
            && self.arg(index) == Some(0)
            && self.op(index + 1) == Some(Op::STORE_NAME)
            && operand_text(self.instrs.get(index + 1)?) == ANNOTATION_SET
        {
            return Some(index + 2);
        }
        if index + 3 >= end
            || self.op(index) != Some(Op::LOAD_NAME)
            || operand_text(self.instrs.get(index)?) != ANNOTATION_SET
            || self.op(index + 1) != Some(Op::LOAD_CONST)
            || self.op(index + 2) != Some(Op::SET_ADD)
            || self.arg(index + 2) != Some(1)
            || self.op(index + 3) != Some(Op::POP_TOP)
        {
            return None;
        }
        let marker = integer(self.instrs.get(index + 1)?.arg_val.as_ref()?)?;
        let annotation = self.deferred_annotations.get(&marker)?;
        let annotated = annotation_after(
            statements,
            Annotation {
                target: annotation.target.clone(),
                value: annotation.value.clone(),
            },
        );
        statements.push(annotated);
        Some(index + 4)
    }
}

fn annotation_entries(body: &[Stmt]) -> Option<Vec<(Option<i32>, Annotation)>> {
    let (last, prefix) = body.split_last()?;
    let Stmt::ReturnStmt {
        value: Some(result),
        ..
    } = last
    else {
        return None;
    };
    let Expr::DictExpr { entries } = result.as_ref() else {
        return None;
    };
    let (guard, definitions) = prefix.split_first()?;
    let Stmt::IfStmt {
        condition,
        then_body,
        else_body,
    } = guard
    else {
        return None;
    };
    if !else_body.is_empty()
        || !matches!(then_body.as_slice(), [Stmt::RaiseStmt { exception: Some(exception), from: None }]
            if is_name(exception, "NotImplementedError"))
        || !matches!(condition.as_ref(), Expr::CompareExpr { left, comparators }
            if is_name(left, "format") && matches!(comparators.as_slice(), [(op, limit)] if op == ">" && is_format_limit(limit)))
    {
        return None;
    }
    let mut annotations = Vec::new();
    for definition in definitions {
        let (marker, definition) = match definition {
            Stmt::IfStmt {
                condition,
                then_body,
                else_body,
            } if else_body.is_empty() => {
                let [assignment] = then_body.as_slice() else {
                    return None;
                };
                (Some(annotation_marker(condition)?), assignment)
            }
            assignment => (None, assignment),
        };
        let Stmt::AssignStmt { targets, value } = definition else {
            return None;
        };
        let [target] = targets.as_slice() else {
            return None;
        };
        let key = subscript_key(
            target,
            |expr| matches!(expr, Expr::DictExpr { entries } if entries.is_empty()),
        )?;
        annotations.push((
            marker,
            Annotation {
                target: key.to_owned(),
                value: value.clone(),
            },
        ));
    }
    for (key, value) in entries {
        let Expr::ConstantExpr {
            value: Some(Value::String(key)),
        } = key.as_ref()?
        else {
            return None;
        };
        annotations.push((
            None,
            Annotation {
                target: key.clone(),
                value: Box::new(value.clone()),
            },
        ));
    }
    (!annotations.is_empty()).then_some(annotations)
}

fn is_format_limit(limit: &Expr) -> bool {
    let is_integer = |expr: &Expr, expected| matches!(expr, Expr::ConstantExpr { value: Some(value) } if integer(value) == Some(expected));
    // The compiler's inline 2 can also be reconstructed from the unused pool entry 2.
    is_integer(limit, 2)
        || matches!(limit, Expr::BinaryExpr { left, op, right }
            if op == "*" && is_integer(left, 2) && is_integer(right, 1))
}

fn annotation_marker(condition: &Expr) -> Option<i32> {
    let Expr::CompareExpr { left, comparators } = condition else {
        return None;
    };
    let [(op, sequence)] = comparators.as_slice() else {
        return None;
    };
    if op != "in" || !is_name(sequence, ANNOTATION_SET) {
        return None;
    }
    let Expr::ConstantExpr { value: Some(value) } = left.as_ref() else {
        return None;
    };
    integer(value)
}

fn subscript_key(target: &Expr, matches_object: impl FnOnce(&Expr) -> bool) -> Option<&str> {
    let Expr::SubscriptExpr { target, index } = target else {
        return None;
    };
    if !matches_object(target) {
        return None;
    }
    match index.as_ref() {
        Expr::ConstantExpr {
            value: Some(Value::String(name)),
        } => Some(name),
        _ => None,
    }
}

fn annotation_after(statements: &mut Vec<Stmt>, annotation: Annotation) -> Stmt {
    let value = statements
        .last()
        .is_some_and(|stmt| initializes(stmt, &annotation.target))
        .then(|| statements.pop())
        .flatten()
        .and_then(take_initializer);
    annotation_statement(annotation, value)
}

fn annotation_statement(annotation: Annotation, value: Option<Box<Expr>>) -> Stmt {
    Stmt::AnnotatedAssignStmt {
        target: Box::new(name(annotation.target)),
        annotation: annotation.value,
        value,
    }
}

fn take_initializer(stmt: Stmt) -> Option<Box<Expr>> {
    match stmt {
        Stmt::AssignStmt { value, .. } => Some(value),
        _ => None,
    }
}

fn initializes(stmt: &Stmt, annotation: &str) -> bool {
    matches!(stmt, Stmt::AssignStmt { targets, .. } if matches!(targets.as_slice(), [target] if is_name(target, annotation)))
}

fn is_name(expr: &Expr, expected: &str) -> bool {
    matches!(expr, Expr::NameExpr { name } if name == expected)
}

fn integer(value: &Value) -> Option<i32> {
    match value {
        Value::Integer(value) => Some(*value),
        Value::Long(value) => i32::try_from(*value).ok(),
        _ => None,
    }
}
