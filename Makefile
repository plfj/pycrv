SHELL := bash
.SHELLFLAGS := -eu -o pipefail -c
.DELETE_ON_ERROR:
MAKEFLAGS += --warn-undefined-variables --no-builtin-rules

CARGO       ?= cargo
LOCKED      ?= --locked
FEATURES    ?=
ARGS        ?=
RUSTFLAGS   ?=

FEATURE_FLAG := $(if $(FEATURES),--features $(FEATURES),--all-features)
CARGO_FLAGS  := $(LOCKED) $(FEATURE_FLAG)

# Make has no jobserver for -j1, so pass that limit directly to Cargo.
CARGO_JOBS  = $(filter -j1,$(MFLAGS))
BUILD_FLAGS = $(CARGO_FLAGS) $(CARGO_JOBS)

# A leading + keeps the jobserver pipe open. Make can mask it in MAKEFLAGS
# before expanding the recipe, so also give Cargo the pipe option directly.
# Leave recipes non-recursive in -n, -q, and -t modes.
MAKE_SHORT_FLAGS = $(filter-out --%,$(firstword $(MFLAGS)))
MAKE_NO_EXEC     = $(or $(findstring n,$(MAKE_SHORT_FLAGS)),$(findstring q,$(MAKE_SHORT_FLAGS)),$(findstring t,$(MAKE_SHORT_FLAGS)))
JOBSERVER_PIPE   = $(filter-out --jobserver-auth=fifo:%,$(filter --jobserver-auth=% --jobserver-fds=%,$(MFLAGS)))
CARGO_PREFIX     = $(if $(MAKE_NO_EXEC),,$(if $(JOBSERVER_PIPE),+CARGO_MAKEFLAGS='-j $(JOBSERVER_PIPE)' ))

.DEFAULT_GOAL := help
.PHONY: help build release run test check fmt fmt-fix clippy lint doc audit deny \
        coverage watch install clean ci

help: ## Show this help
	@awk 'BEGIN {FS = ":.*## "} /^[a-zA-Z_-]+:.*## / {printf "  \033[36m%-10s\033[0m %s\n", $$1, $$2}' $(MAKEFILE_LIST)
	@echo '  Use make -jN <target> to limit Cargo compilation to N jobs.'

build: ## Debug build
	$(CARGO_PREFIX)$(CARGO) build $(BUILD_FLAGS)

release: ## Optimized build
	$(CARGO_PREFIX)$(CARGO) build --release $(BUILD_FLAGS)

run: ## Run the binary (ARGS="...")
	$(CARGO_PREFIX)$(CARGO) run $(BUILD_FLAGS) -- $(ARGS)

test: ## Run tests
	$(CARGO_PREFIX)$(CARGO) test $(BUILD_FLAGS)

check: ## Fast type-check
	$(CARGO_PREFIX)$(CARGO) check $(BUILD_FLAGS) --all-targets

fmt: ## Verify formatting
	$(CARGO) fmt --all -- --check

fmt-fix: ## Apply formatting
	$(CARGO) fmt --all

clippy: ## Lint, warnings are errors
	$(CARGO_PREFIX)$(CARGO) clippy $(BUILD_FLAGS) --all-targets -- -D warnings

lint: fmt clippy ## fmt + clippy

doc: ## Build docs, warnings are errors
	$(CARGO_PREFIX)RUSTDOCFLAGS="-D warnings" $(CARGO) doc $(BUILD_FLAGS) --no-deps

audit: ## Scan deps for advisories (needs cargo-audit)
	@command -v cargo-audit >/dev/null || { echo "install: cargo install cargo-audit"; exit 1; }
	$(CARGO) audit

deny: ## License/ban/advisory checks (needs cargo-deny)
	@command -v cargo-deny >/dev/null || { echo "install: cargo install cargo-deny"; exit 1; }
	$(CARGO) deny $(CARGO_FLAGS) check

coverage: ## HTML coverage report (needs cargo-llvm-cov)
	@command -v cargo-llvm-cov >/dev/null || { echo "install: cargo install cargo-llvm-cov"; exit 1; }
	$(CARGO_PREFIX)$(CARGO) llvm-cov $(BUILD_FLAGS) --html

watch: ## Re-run check on change (needs cargo-watch)
	@command -v cargo-watch >/dev/null || { echo "install: cargo install cargo-watch"; exit 1; }
	$(CARGO_PREFIX)$(CARGO) watch -x "check $(strip $(BUILD_FLAGS))"

install: ## Install binary from this path
	$(CARGO_PREFIX)$(CARGO) install --path . $(LOCKED) $(CARGO_JOBS) --force

clean: ## Remove build artifacts
	$(CARGO) clean

ci: export RUSTFLAGS := $(strip $(RUSTFLAGS) -D warnings)
ci: fmt clippy test doc ## Full local CI gate
