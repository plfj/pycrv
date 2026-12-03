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

.DEFAULT_GOAL := help
.PHONY: help build release run test check fmt fmt-fix clippy lint doc audit deny \
        coverage watch install clean ci

help: ## Show this help
	@awk 'BEGIN {FS = ":.*## "} /^[a-zA-Z_-]+:.*## / {printf "  \033[36m%-10s\033[0m %s\n", $$1, $$2}' $(MAKEFILE_LIST)

build: ## Debug build
	$(CARGO) build $(CARGO_FLAGS)

release: ## Optimized build
	$(CARGO) build --release $(CARGO_FLAGS)

run: ## Run the binary (ARGS="...")
	$(CARGO) run $(LOCKED) $(FEATURE_FLAG) -- $(ARGS)

test: ## Run tests
	$(CARGO) test $(CARGO_FLAGS)

check: ## Fast type-check
	$(CARGO) check $(CARGO_FLAGS) --all-targets

fmt: ## Verify formatting
	$(CARGO) fmt --all -- --check

fmt-fix: ## Apply formatting
	$(CARGO) fmt --all

clippy: ## Lint, warnings are errors
	$(CARGO) clippy $(CARGO_FLAGS) --all-targets -- -D warnings

lint: fmt clippy ## fmt + clippy

doc: ## Build docs, warnings are errors
	RUSTDOCFLAGS="-D warnings" $(CARGO) doc $(CARGO_FLAGS) --no-deps

audit: ## Scan deps for advisories (needs cargo-audit)
	@command -v cargo-audit >/dev/null || { echo "install: cargo install cargo-audit"; exit 1; }
	$(CARGO) audit

deny: ## License/ban/advisory checks (needs cargo-deny)
	@command -v cargo-deny >/dev/null || { echo "install: cargo install cargo-deny"; exit 1; }
	$(CARGO) deny $(CARGO_FLAGS) check

coverage: ## HTML coverage report (needs cargo-llvm-cov)
	@command -v cargo-llvm-cov >/dev/null || { echo "install: cargo install cargo-llvm-cov"; exit 1; }
	$(CARGO) llvm-cov $(CARGO_FLAGS) --html

watch: ## Re-run check on change (needs cargo-watch)
	@command -v cargo-watch >/dev/null || { echo "install: cargo install cargo-watch"; exit 1; }
	$(CARGO) watch -x "check $(CARGO_FLAGS)"

install: ## Install binary from this path
	$(CARGO) install --path . $(LOCKED) --force

clean: ## Remove build artifacts
	$(CARGO) clean

ci: export RUSTFLAGS := $(strip $(RUSTFLAGS) -D warnings)
ci: fmt clippy test doc ## Full local CI gate
