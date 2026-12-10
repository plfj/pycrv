//! Normalized opcode numbers and instruction classifications.

/// Normalized opcode numbers shared by bytecode consumers.
pub struct OpCodes;

macro_rules! named_op_codes {
    ($($name:ident = $value:literal),* $(,)?) => {
        $(
            #[doc = concat!("Normalized opcode for `", stringify!($name), "`.")]
            pub const $name: i32 = $value;
        )*
        pub(crate) const NAMED: &'static [(&'static str, i32)] = &[
            $((stringify!($name), $value)),*
        ];
    };
}

impl OpCodes {
    named_op_codes! {
        CACHE = 0,
        POP_TOP = 1,
        PUSH_NULL = 2,
        INTERPRETER_EXIT = 3,
        END_FOR = 4,
        END_SEND = 5,
        NOP = 9,
        UNARY_POSITIVE = 10,
        UNARY_NEGATIVE = 11,
        UNARY_NOT = 12,
        UNARY_INVERT = 15,
        BINARY_SUBSCR = 25,
        BINARY_SLICE = 26,
        STORE_SLICE = 27,
        GET_LEN = 30,
        MATCH_MAPPING = 31,
        MATCH_SEQUENCE = 32,
        MATCH_KEYS = 33,
        PUSH_EXC_INFO = 35,
        CHECK_EXC_MATCH = 36,
        CHECK_EG_MATCH = 37,
        WITH_EXCEPT_START = 49,
        GET_AITER = 50,
        GET_ANEXT = 51,
        BEFORE_ASYNC_WITH = 52,
        BEFORE_WITH = 53,
        END_ASYNC_FOR = 54,
        CLEANUP_THROW = 55,
        STORE_SUBSCR = 60,
        DELETE_SUBSCR = 61,
        GET_ITER = 68,
        GET_YIELD_FROM_ITER = 69,
        LOAD_BUILD_CLASS = 71,
        LOAD_ASSERTION_ERROR = 74,
        RETURN_GENERATOR = 75,
        RETURN_VALUE = 83,
        SETUP_ANNOTATIONS = 85,
        LEGACY_SETUP_FINALLY = 1000,
        LEGACY_POP_BLOCK = 1001,
        LEGACY_END_FINALLY = 1002,
        LEGACY_JUMP_IF_NOT_EXC_MATCH = 1003,
        LEGACY_DUP_TOP = 1004,
        LEGACY_CALL_FUNCTION_KW = 1005,
        LEGACY_BUILD_MAP_UNPACK = 1006,
        LEGACY_SETUP_WITH = 1007,
        LEGACY_YIELD_FROM = 1008,
        SET_FUNCTION_ATTRIBUTE = 1009,
        CONVERT_VALUE = 1010,
        FORMAT_SIMPLE = 1011,
        FORMAT_WITH_SPEC = 1012,
        LOAD_SPECIAL = 1013,
        NOT_TAKEN = 1014,
        LEGACY_ROT_TWO = 1015,
        LEGACY_ROT_THREE = 1016,
        LEGACY_ROT_FOUR = 1017,
        LEGACY_DUP_TOP_TWO = 1018,
        LEGACY_LIST_TO_TUPLE = 1019,
        LEGACY_BUILD_TUPLE_UNPACK = 1020,
        LEGACY_BUILD_LIST_UNPACK = 1021,
        LEGACY_BUILD_TUPLE_UNPACK_WITH_CALL = 1022,
        LEGACY_CALL_FINALLY = 1023,
        LEGACY_COPY_DICT_WITHOUT_KEYS = 1024,
        LEGACY_ROT_N = 1025,
        LEGACY_PREP_RERAISE_STAR = 1026,
        LEGACY_ASYNC_GEN_WRAP = 1027,
        LEGACY_BUILD_MAP_UNPACK_WITH_CALL = 1028,
        LEGACY_BUILD_SET_UNPACK = 1029,
        LEGACY_LOAD_CLASSDEREF = 1030,
        IMPORT_STAR = 1031,
        TO_BOOL = 1032,
        LOAD_LOCALS = 87,
        POP_EXCEPT = 89,
        STORE_NAME = 90,
        DELETE_NAME = 91,
        UNPACK_SEQUENCE = 92,
        FOR_ITER = 93,
        UNPACK_EX = 94,
        STORE_ATTR = 95,
        DELETE_ATTR = 96,
        STORE_GLOBAL = 97,
        DELETE_GLOBAL = 98,
        SWAP = 99,
        LOAD_CONST = 100,
        LOAD_NAME = 101,
        BUILD_TUPLE = 102,
        BUILD_LIST = 103,
        BUILD_SET = 104,
        BUILD_MAP = 105,
        LOAD_ATTR = 106,
        COMPARE_OP = 107,
        IMPORT_NAME = 108,
        IMPORT_FROM = 109,
        JUMP_FORWARD = 110,
        POP_JUMP_IF_FALSE = 114,
        POP_JUMP_IF_TRUE = 115,
        LOAD_GLOBAL = 116,
        IS_OP = 117,
        CONTAINS_OP = 118,
        RERAISE = 119,
        COPY = 120,
        RETURN_CONST = 121,
        BINARY_OP = 122,
        SEND = 123,
        LOAD_FAST = 124,
        STORE_FAST = 125,
        DELETE_FAST = 126,
        LOAD_FAST_CHECK = 127,
        POP_JUMP_IF_NOT_NONE = 128,
        POP_JUMP_IF_NONE = 129,
        RAISE_VARARGS = 130,
        GET_AWAITABLE = 131,
        MAKE_FUNCTION = 132,
        BUILD_SLICE = 133,
        JUMP_BACKWARD_NO_INTERRUPT = 134,
        MAKE_CELL = 135,
        LOAD_CLOSURE = 136,
        LOAD_DEREF = 137,
        STORE_DEREF = 138,
        DELETE_DEREF = 139,
        JUMP_BACKWARD = 140,
        LOAD_SUPER_ATTR = 141,
        CALL_FUNCTION_EX = 142,
        LOAD_FAST_AND_CLEAR = 143,
        EXTENDED_ARG = 144,
        LIST_APPEND = 145,
        SET_ADD = 146,
        MAP_ADD = 147,
        COPY_FREE_VARS = 149,
        YIELD_VALUE = 150,
        RESUME = 151,
        MATCH_CLASS = 152,
        FORMAT_VALUE = 155,
        BUILD_CONST_KEY_MAP = 156,
        BUILD_STRING = 157,
        BUILD_INTERPOLATION = 1050,
        BUILD_TEMPLATE = 1051,
        LIST_EXTEND = 162,
        SET_UPDATE = 163,
        DICT_MERGE = 164,
        DICT_UPDATE = 165,
        CALL = 171,
        KW_NAMES = 172,
        CALL_INTRINSIC_1 = 173,
        CALL_INTRINSIC_2 = 174,
        LOAD_FROM_DICT_OR_GLOBALS = 175,
        LOAD_FROM_DICT_OR_DEREF = 176,
    }

    /// Returns the number of inline cache entries for this opcode.
    pub fn get_cache_entries(opcode: i32) -> i32 {
        match opcode {
            Self::BINARY_SUBSCR
            | Self::STORE_SUBSCR
            | Self::UNPACK_SEQUENCE
            | Self::FOR_ITER
            | Self::COMPARE_OP
            | Self::BINARY_OP
            | Self::SEND
            | Self::LOAD_SUPER_ATTR => 1,
            Self::STORE_ATTR | Self::LOAD_GLOBAL => 4,
            Self::LOAD_ATTR => 9,
            Self::CALL => 3,
            _ => 0,
        }
    }

    /// Returns whether the opcode jumps relatively forward.
    pub fn is_relative_forward_jump(opcode: i32) -> bool {
        matches!(
            opcode,
            Self::JUMP_FORWARD
                | Self::POP_JUMP_IF_FALSE
                | Self::POP_JUMP_IF_TRUE
                | Self::POP_JUMP_IF_NOT_NONE
                | Self::POP_JUMP_IF_NONE
        )
    }

    /// Returns whether the jump has a conditional fallthrough.
    pub fn is_conditional_jump(opcode: i32) -> bool {
        matches!(
            opcode,
            Self::POP_JUMP_IF_FALSE
                | Self::POP_JUMP_IF_TRUE
                | Self::POP_JUMP_IF_NOT_NONE
                | Self::POP_JUMP_IF_NONE
        )
    }

    /// Returns whether the opcode jumps relatively backward.
    pub fn is_relative_backward_jump(opcode: i32) -> bool {
        matches!(
            opcode,
            Self::JUMP_BACKWARD | Self::JUMP_BACKWARD_NO_INTERRUPT
        )
    }

    /// Returns whether the opcode is a jump.
    pub fn is_jump(opcode: i32) -> bool {
        Self::is_relative_forward_jump(opcode)
            || Self::is_relative_backward_jump(opcode)
            || matches!(
                opcode,
                Self::FOR_ITER
                    | Self::SEND
                    | Self::LEGACY_JUMP_IF_NOT_EXC_MATCH
                    | Self::LEGACY_CALL_FINALLY
            )
    }

    pub(crate) fn requires_target(opcode: i32) -> bool {
        Self::is_jump(opcode)
            || matches!(opcode, Self::LEGACY_SETUP_FINALLY | Self::LEGACY_SETUP_WITH)
    }

    /// Returns whether the instruction terminates a basic block.
    pub fn is_terminator(opcode: i32) -> bool {
        matches!(
            opcode,
            Self::RETURN_VALUE
                | Self::RETURN_CONST
                | Self::INTERPRETER_EXIT
                | Self::RAISE_VARARGS
                | Self::RERAISE
                | Self::JUMP_FORWARD
                | Self::JUMP_BACKWARD
                | Self::JUMP_BACKWARD_NO_INTERRUPT
        )
    }
}
