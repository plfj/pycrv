//! Python expressions and statements.

use std::fmt;

use crate::model::python_code_object::PythonValue;

/// The Python ellipsis singleton.
#[derive(Clone, Copy, Debug)]
pub struct PyEllipsis {
    _private: (),
}

impl PyEllipsis {
    /// The single ellipsis value.
    pub const INSTANCE: &'static Self = &Self { _private: () };
}

impl fmt::Display for PyEllipsis {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("...")
    }
}

/// A node of the Python syntax tree.
#[derive(Clone, Debug)]
pub enum AstNode {
    /// Expression subtree.
    ExprNode(ExprNode),
    /// Statement subtree.
    StmtNode(StmtNode),
    /// Pattern subtree.
    PatternNode(PatternNode),
}

/// A Python expression.
#[derive(Clone, Debug)]
pub enum ExprNode {
    /// Literal value.
    ConstantExpr {
        /// Decoded constant, with `None` representing `None` in Python.
        value: Option<PythonValue>,
    },
    /// Reference to a name.
    NameExpr {
        /// Referenced identifier.
        name: String,
    },
    /// Reference to the built-in assertion exception.
    AssertionErrorExpr,
    /// Unary operation.
    UnaryExpr {
        /// Operator spelling.
        op: String,
        /// Operand.
        operand: Box<Self>,
    },
    /// Binary operation.
    BinaryExpr {
        /// Left operand.
        left: Box<Self>,
        /// Operator spelling.
        op: String,
        /// Right operand.
        right: Box<Self>,
    },
    /// One or more chained comparisons.
    CompareExpr {
        /// First operand.
        left: Box<Self>,
        /// Comparison operators and their right-hand operands.
        comparators: Vec<(String, Self)>,
    },
    /// Short-circuit Boolean operation.
    BoolOpExpr {
        /// Operator spelling.
        op: String,
        /// Operands in evaluation order.
        values: Vec<Self>,
    },
    /// Conditional expression.
    TernaryExpr {
        /// Branch condition.
        condition: Box<Self>,
        /// Value when the condition succeeds.
        if_true: Box<Self>,
        /// Value when the condition fails.
        if_false: Box<Self>,
    },
    /// Function call.
    CallExpr {
        /// Called expression.
        function: Box<Self>,
        /// Positional arguments in order.
        arguments: Vec<Self>,
        /// Named arguments.
        keyword_arguments: Vec<(String, Self)>,
        /// Interleaved keyword arguments and unpackings, if present.
        keyword_sequence: Option<Vec<(Option<String>, Self)>>,
    },
    /// Subscription or slicing operation.
    SubscriptExpr {
        /// Subscribed object.
        target: Box<Self>,
        /// Index or slice.
        index: Box<Self>,
    },
    /// Attribute lookup.
    AttributeExpr {
        /// Object whose attribute is accessed.
        target: Box<Self>,
        /// Attribute identifier.
        attribute: String,
    },
    /// Slice expression.
    SliceExpr {
        /// Inclusive lower bound, if supplied.
        lower: Option<Box<Self>>,
        /// Exclusive upper bound, if supplied.
        upper: Option<Box<Self>>,
        /// Stride, if supplied.
        step: Option<Box<Self>>,
    },
    /// List display.
    ListExpr {
        /// Element expressions in order.
        elements: Vec<Self>,
    },
    /// Tuple display.
    TupleExpr {
        /// Element expressions in order.
        elements: Vec<Self>,
    },
    /// Set display.
    SetExpr {
        /// Element expressions in order.
        elements: Vec<Self>,
    },
    /// Dictionary display.
    DictExpr {
        /// Key and value expressions; absent keys denote unpacking.
        entries: Vec<(Option<Self>, Self)>,
    },
    /// List comprehension.
    ListCompExpr {
        /// Element yielded by the comprehension.
        element: Box<Self>,
        /// Iteration and filtering clauses.
        clauses: Vec<ComprehensionClause>,
    },
    /// Set comprehension.
    SetCompExpr {
        /// Element yielded by the comprehension.
        element: Box<Self>,
        /// Iteration and filtering clauses.
        clauses: Vec<ComprehensionClause>,
    },
    /// Dictionary comprehension.
    DictCompExpr {
        /// Key yielded by the comprehension.
        key: Box<Self>,
        /// Value yielded by the comprehension.
        value: Box<Self>,
        /// Iteration and filtering clauses.
        clauses: Vec<ComprehensionClause>,
    },
    /// Generator expression.
    GeneratorExpr {
        /// Element yielded by the generator.
        element: Box<Self>,
        /// Iteration and filtering clauses.
        clauses: Vec<ComprehensionClause>,
    },
    /// Assignment expression.
    NamedExpr {
        /// Assignment target.
        target: Box<Self>,
        /// Assigned value.
        value: Box<Self>,
    },
    /// Anonymous function expression.
    LambdaExpr {
        /// Rendered parameter declarations.
        parameters: Vec<String>,
        /// Returned expression.
        body: Box<Self>,
    },
    /// Yield expression.
    YieldExpr {
        /// Value to yield, if supplied.
        value: Option<Box<Self>>,
    },
    /// Delegated yield expression.
    YieldFromExpr {
        /// Delegated iterator expression.
        value: Box<Self>,
    },
    /// Await expression.
    AwaitExpr {
        /// Awaited value.
        value: Box<Self>,
    },
    /// Replacement field in a formatted string.
    FormattedValueExpr {
        /// Value being formatted.
        value: Box<Self>,
        /// Explicit conversion, if supplied.
        conversion: Option<String>,
        /// Explicit format specifier, if supplied.
        format_spec: Option<Box<Self>>,
    },
    /// Formatted string with literal and replacement parts.
    JoinedStrExpr {
        /// String parts in evaluation order.
        parts: Vec<Self>,
    },
    /// Positional unpacking.
    StarredExpr {
        /// Iterable to unpack.
        value: Box<Self>,
    },
    /// Keyword unpacking.
    DoubleStarredExpr {
        /// Mapping to unpack.
        value: Box<Self>,
    },
    /// Function object awaiting assignment or decoration.
    FunctionExpr {
        /// Function name.
        name: String,
        /// Rendered parameter declarations.
        parameters: Vec<String>,
        /// Function body.
        body: Vec<StmtNode>,
        /// Decorator expressions, if present.
        decorators: Option<Vec<Self>>,
        /// Type parameter declarations, if present.
        type_params: Option<Vec<String>>,
        /// Whether the function is asynchronous.
        is_async: bool,
        /// Return annotation, if present.
        return_type: Option<String>,
    },
    /// Class object awaiting assignment or decoration.
    ClassExpr {
        /// Class name.
        name: String,
        /// Base class expressions.
        bases: Vec<Self>,
        /// Keyword arguments in the class header.
        keywords: Vec<(String, Self)>,
        /// Class body.
        body: Vec<StmtNode>,
        /// Decorator expressions, if present.
        decorators: Option<Vec<Self>>,
        /// Type parameter declarations, if present.
        type_params: Option<Vec<String>>,
    },
    /// Type alias awaiting assignment.
    TypeAliasExpr {
        /// Alias name.
        name: String,
        /// Type parameter declarations.
        type_params: Vec<String>,
        /// Aliased expression.
        value: Box<Self>,
    },
    /// Base expression carrying generic type parameters.
    GenericBaseExpr {
        /// Type parameter declarations.
        type_params: Vec<String>,
    },
}

/// One iteration and filtering clause in a comprehension.
#[derive(Clone, Debug)]
pub struct ComprehensionClause {
    /// Iteration target.
    pub target: ExprNode,
    /// Iterable expression.
    pub iterator: ExprNode,
    /// Conditions in evaluation order.
    pub filters: Vec<ExprNode>,
    /// Whether the iteration is asynchronous.
    pub is_async: bool,
    /// Optional per-filter flags indicating a threaded branch.
    pub filter_threaded: Option<Vec<bool>>,
}

/// A Python statement.
#[derive(Clone, Debug)]
pub enum StmtNode {
    /// An expression evaluated as a statement.
    ExprStmt {
        /// Expression to evaluate.
        expression: Box<ExprNode>,
    },
    /// Assignment statement.
    AssignStmt {
        /// Targets in assignment order.
        targets: Vec<ExprNode>,
        /// Assigned expression.
        value: Box<ExprNode>,
    },
    /// An annotated assignment, possibly without an initial value.
    AnnotatedAssignStmt {
        /// Annotated target.
        target: Box<ExprNode>,
        /// Annotation expression.
        annotation: Box<ExprNode>,
        /// Initial value, if supplied.
        value: Option<Box<ExprNode>>,
    },
    /// Augmented assignment statement.
    AugAssignStmt {
        /// Updated target.
        target: Box<ExprNode>,
        /// Augmented operator spelling.
        op: String,
        /// Right-hand operand.
        value: Box<ExprNode>,
    },
    /// Deletion statement.
    DeleteStmt {
        /// Targets in deletion order.
        targets: Vec<ExprNode>,
    },
    /// Conditional statement.
    IfStmt {
        /// Branch condition.
        condition: Box<ExprNode>,
        /// Statements executed on success.
        then_body: Vec<Self>,
        /// Statements executed on failure.
        else_body: Vec<Self>,
    },
    /// Condition-controlled loop.
    WhileStmt {
        /// Loop condition.
        condition: Box<ExprNode>,
        /// Loop body.
        body: Vec<Self>,
        /// Statements executed on normal completion.
        else_body: Vec<Self>,
    },
    /// Iterator-controlled loop.
    ForStmt {
        /// Iteration target.
        target: Box<ExprNode>,
        /// Iterable expression.
        iterator: Box<ExprNode>,
        /// Loop body.
        body: Vec<Self>,
        /// Statements executed on normal completion.
        else_body: Vec<Self>,
        /// Whether iteration is asynchronous.
        is_async: bool,
    },
    /// Protected body with exception handling clauses.
    TryStmt {
        /// Protected body.
        body: Vec<Self>,
        /// Exception handlers in source order.
        handlers: Vec<ExceptClause>,
        /// Statements executed on successful completion of the body.
        else_body: Vec<Self>,
        /// Finalization statements, if present.
        finally_body: Option<Vec<Self>>,
    },
    /// Raises or reraises an exception.
    RaiseStmt {
        /// Exception expression, if supplied.
        exception: Option<Box<ExprNode>>,
        /// Explicit exception cause, if supplied.
        from: Option<Box<ExprNode>>,
    },
    /// Returns from a function.
    ReturnStmt {
        /// Returned value, if supplied.
        value: Option<Box<ExprNode>>,
        /// Whether this return was decoded from `RETURN_CONST`.
        from_return_const: bool,
    },
    /// Exits the enclosing loop.
    BreakStmt,
    /// Continues the enclosing loop.
    ContinueStmt,
    /// Empty statement.
    PassStmt,
    /// Assertion statement.
    AssertStmt {
        /// Asserted condition.
        test: Box<ExprNode>,
        /// Failure message, if supplied.
        message: Option<Box<ExprNode>>,
    },
    /// Declares enclosing-scope bindings.
    NonlocalStmt {
        /// Declared variable names.
        names: Vec<String>,
    },
    /// Declares global bindings.
    GlobalStmt {
        /// Declared variable names.
        names: Vec<String>,
    },
    /// Function definition.
    FunctionDefStmt {
        /// Function name.
        name: String,
        /// Rendered parameter declarations.
        parameters: Vec<String>,
        /// Function body.
        body: Vec<Self>,
        /// Decorator expressions, if present.
        decorators: Option<Vec<ExprNode>>,
        /// Whether the function is asynchronous.
        is_async: bool,
        /// Type parameter declarations, if present.
        type_params: Option<Vec<String>>,
        /// Return annotation, if present.
        return_type: Option<String>,
    },
    /// Class definition.
    ClassDefStmt {
        /// Class name.
        name: String,
        /// Base class expressions.
        bases: Vec<ExprNode>,
        /// Keyword arguments in the class header.
        keywords: Vec<(String, ExprNode)>,
        /// Class body.
        body: Vec<Self>,
        /// Decorator expressions, if present.
        decorators: Option<Vec<ExprNode>>,
        /// Type parameter declarations, if present.
        type_params: Option<Vec<String>>,
    },
    /// Type alias declaration.
    TypeAliasStmt {
        /// Alias name.
        name: String,
        /// Type parameter declarations.
        type_params: Vec<String>,
        /// Aliased expression.
        value: Box<ExprNode>,
    },
    /// Module import.
    ImportStmt {
        /// Module names and their bindings.
        names: Vec<ImportAlias>,
    },
    /// Import from an absolute or relative module.
    ImportFromStmt {
        /// Module name, if supplied.
        module: Option<String>,
        /// Imported names and their bindings.
        names: Vec<ImportAlias>,
        /// Relative import level.
        level: i32,
    },
    /// Context manager statement.
    WithStmt {
        /// Context expressions and bindings in order.
        items: Vec<WithItem>,
        /// Managed body.
        body: Vec<Self>,
        /// Whether context management is asynchronous.
        is_async: bool,
    },
    /// Structural pattern matching statement.
    MatchStmt {
        /// Value matched by each case.
        subject: Box<ExprNode>,
        /// Cases in source order.
        cases: Vec<MatchCase>,
    },
}

/// One exception handler clause.
#[derive(Clone, Debug)]
pub struct ExceptClause {
    /// Exception type expression, if supplied.
    pub exception_type: Option<ExprNode>,
    /// Exception binding, if supplied.
    pub variable_name: Option<String>,
    /// Handler body.
    pub body: Vec<StmtNode>,
    /// Whether the clause uses `except*`.
    pub is_star: bool,
}

/// An imported name and its optional local alias.
#[derive(Clone, Debug)]
pub struct ImportAlias {
    /// Imported name.
    pub name: String,
    /// Explicit local name, if supplied.
    pub as_name: Option<String>,
}

/// One item in a context manager header.
#[derive(Clone, Debug)]
pub struct WithItem {
    /// Context manager expression.
    pub context_expr: ExprNode,
    /// Optional assignment target.
    pub optional_vars: Option<ExprNode>,
}

/// A pattern in a `match` case.
#[derive(Clone, Debug)]
pub enum PatternNode {
    /// Value comparison pattern.
    MatchValuePattern {
        /// Value to match.
        value: ExprNode,
    },
    /// Alternatives in an or-pattern.
    MatchOrPattern {
        /// Alternatives in matching order.
        patterns: Vec<Self>,
    },
    /// Sequence pattern.
    MatchSequencePattern {
        /// Element patterns in order.
        patterns: Vec<Self>,
        /// Whether to use brackets rather than parentheses.
        is_list: bool,
    },
    /// Class pattern.
    MatchClassPattern {
        /// Class being matched.
        class_name: ExprNode,
        /// Positional and keyword patterns.
        patterns: Vec<Self>,
    },
    /// Keyword in a class pattern.
    MatchKeywordPattern {
        /// Attribute being tested.
        attribute: String,
        /// Pattern for the attribute value.
        pattern: Box<Self>,
    },
    /// Mapping pattern.
    MatchMappingPattern {
        /// Key expressions and corresponding value patterns.
        entries: Vec<(ExprNode, Self)>,
        /// Optional remainder pattern.
        rest: Option<Box<Self>>,
    },
    /// Starred capture in a sequence pattern.
    MatchStarPattern {
        /// Captured name.
        name: String,
    },
    /// Pattern with a name binding.
    MatchAsPattern {
        /// Matched subpattern, if present.
        pattern: Option<Box<Self>>,
        /// Captured name.
        name: String,
    },
    /// Wildcard pattern.
    MatchWildcardPattern,
}

/// One case in a structural pattern matching statement.
#[derive(Clone, Debug)]
pub struct MatchCase {
    /// Tested pattern.
    pub pattern: PatternNode,
    /// Additional condition, if supplied.
    pub guard: Option<ExprNode>,
    /// Statements run on a match.
    pub body: Vec<StmtNode>,
}
