//! Python `.pyc` decompilation and bytecode verification for `CPython` 3.8–3.15.
//!
//! Load a compiled code object with [`PyBridge`](core::py_bridge::PyBridge),
//! reconstruct its syntax tree with [`StructuralDecompiler`](decompiler::structural_decompiler::StructuralDecompiler),
//! and convert the tree to Python source with [`PythonEmitter`](decompiler::python_emitter::PythonEmitter).
//!
//! [`BytecodeComparer`](verification::bytecode_comparer::BytecodeComparer)
//! recompiles recovered source with a matching interpreter and compares normalized
//! bytecode, including nested code objects, without executing the programs.
//! [`ControlFlowGraph`](cfg::control_flow_graph::ControlFlowGraph) exposes the
//! basic blocks and edges for inspecting compiled code.
//!
//! See the [Rust library example](https://github.com/plfj/pycrv#using-the-rust-library)
//! for a complete decompilation and verification workflow.

/// Python abstract syntax tree.
#[path = "AST"]
pub mod ast {
    #[path = "AstBudget.rs"]
    pub(crate) mod ast_budget;
    #[path = "AstNodes.rs"]
    pub mod ast_nodes;
}

/// Analysis passes over the decompiled tree.
#[path = "Analysis"]
pub mod analysis {
    #[path = "SyntheticCleanupPass.rs"]
    pub mod synthetic_cleanup_pass;
}

/// Control-flow analysis.
#[path = "CFG"]
pub mod cfg {
    #[path = "BasicBlock.rs"]
    pub mod basic_block;
    #[path = "ControlFlowGraph.rs"]
    pub mod control_flow_graph;
    #[path = "DominatorTree.rs"]
    pub mod dominator_tree;
    #[path = "ExceptionScope.rs"]
    pub mod exception_scope;
    #[path = "LoopAnalysis.rs"]
    pub mod loop_analysis;
}

/// `CPython` discovery and bytecode extraction.
#[path = "Core"]
pub mod core {
    #[path = "ProcessOutput.rs"]
    pub(crate) mod process_output;
    #[path = "PyBridge.rs"]
    pub mod py_bridge;
    #[path = "PythonLocator.rs"]
    pub mod python_locator;
    #[path = "TemporaryDirectory.rs"]
    pub(crate) mod temporary_directory;
}

/// Instruction interpretation and Python source emission.
#[path = "Decompiler"]
pub mod decompiler {
    #[path = "Annotations.rs"]
    mod annotations;
    #[path = "Assignments.rs"]
    mod assignments;
    #[path = "Calls.rs"]
    mod calls;
    #[path = "CompilerArtifacts.rs"]
    mod compiler_artifacts;
    #[path = "Comprehensions.rs"]
    mod comprehensions;
    #[path = "ControlStructures.rs"]
    mod control_structures;
    #[path = "ExceptionRegions.rs"]
    mod exception_regions;
    #[path = "InstructionExecution.rs"]
    mod instruction_execution;
    #[path = "Patterns.rs"]
    mod patterns;
    #[path = "PythonEmitter.rs"]
    pub mod python_emitter;
    #[path = "StructuralDecompiler.rs"]
    pub mod structural_decompiler;
    #[path = "SymbolicStack.rs"]
    pub mod symbolic_stack;
}

/// Bytecode and constant data types.
#[path = "Model"]
pub mod model {
    #[path = "ExceptionTableEntry.rs"]
    pub mod exception_table_entry;
    #[path = "FailFastException.rs"]
    pub mod fail_fast_exception;
    #[path = "FrozenSetValue.rs"]
    pub mod frozen_set_value;
    #[path = "OpCodes.rs"]
    pub mod op_codes;
    #[path = "PythonCodeObject.rs"]
    pub mod python_code_object;
    #[path = "PythonInstruction.rs"]
    pub mod python_instruction;
    #[path = "SliceValue.rs"]
    pub mod slice_value;
}

/// Bytecode and execution verification.
#[path = "Verification"]
pub mod verification {
    #[path = "BytecodeComparer.rs"]
    pub mod bytecode_comparer;
    #[path = "ExecutionVerifier.rs"]
    pub mod execution_verifier;
}
