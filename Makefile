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
