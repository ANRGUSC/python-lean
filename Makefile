export PYTHONHASHSEED := 0
export PATH := $(CURDIR)/.deps/stateright-frontends/engine/target/release:$(PATH)

.PHONY: kernel bootstrap generate verify test compare replay nagini bench

bootstrap:
	python -m pip install -r requirements.txt
	python -m pythonlean.sources
	cargo build --release --locked --manifest-path .deps/stateright-frontends/engine/Cargo.toml --bin stateright-engine

generate:
	python -m pythonlean.generate

verify:
	python -m pythonlean.generate --check
	lake build
	python -m pythonlean.audit
	$(MAKE) kernel

# Replay modules in individual processes. Checking all modules concurrently
# can crash leanchecker 4.36.0 on this project.
kernel:
	@set -e; ulimit -s 65536; for file in PyLean/*.lean; do \
		mod=$$(basename "$$file" .lean); \
		lake env leanchecker -v "PyLean.$$mod"; \
	done

test: verify
	python -m unittest discover -s tests -v

compare: test
	python -m pythonlean.check
	cmp results/summary.json artifacts/summary.json
	$(MAKE) replay

replay:
	python -m pythonlean.check --replay artifacts/traces/*.json

nagini:
	nagini comparison/argmin.py

bench:
	python -m pythonlean.bench
	cmp results/summary.json artifacts/summary.json

.PHONY: schedules
schedules:
	python -m pythonlean.discover
	SAGA_REVISION=pr75 python -m pythonlean.discover
	SAGA_REVISION=pr75 python -m pythonlean.selectors
	@for d in base pr75; do \
		cmp results/$$d/report.json artifacts/$$d/report.json && \
		cmp results/$$d/Discovered.lean artifacts/$$d/Discovered.lean && \
		cmp results/$$d/rounding/choice.json artifacts/$$d/rounding.json || exit 1; \
	done
	cmp results/selectors.json artifacts/selectors.json

.PHONY: development heldout controls
development:
	python -m pythonlean.experiment dev

heldout:
	python -m pythonlean.experiment heldout

controls:
	python -m pythonlean.experiment controls

.PHONY: corpus full
corpus: development heldout controls
	python -m pythonlean.regression

full:
	$(MAKE) bench
	$(MAKE) schedules
	$(MAKE) corpus
	$(MAKE) kernel
