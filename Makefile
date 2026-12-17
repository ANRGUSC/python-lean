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
	$(MAKE) evidence
	$(MAKE) transfer
	$(MAKE) graphs
	$(MAKE) schedules
	$(MAKE) corpus
	$(MAKE) kernel

.PHONY: graphs
graphs:
	$(MAKE) bounds
	$(MAKE) ledger
	python -m pythonlean.dags --check
	python -m venv .deps/dag-env
	.deps/dag-env/bin/pip install networkx==3.6.1 numpy==2.4.1 pydantic==2.12.5 pysmt==0.9.6 z3-solver==4.15.4.0 psutil==7.2.2 scipy==1.17.0
	git init -q .deps/dag-saga
	git -C .deps/dag-saga fetch --depth=1 https://github.com/ANRGUSC/saga.git e48e9aef4064147afcd5777f4fd99821eca8a434
	git -C .deps/dag-saga checkout -q --detach FETCH_HEAD
	.deps/dag-env/bin/python -X faulthandler -m pythonlean.dags_suite --saga .deps/dag-saga --check
	.deps/dag-env/bin/python -m pythonlean.dags_nested --saga .deps/dag-saga --check

.PHONY: evidence transfer
evidence:
	python -m pythonlean.blind_report
	python -m pythonlean.refine --check
	python -m pythonlean.refine --sweep --check
	python -m pythonlean.supplement --check
	python -m pythonlean.ablate --check
	python -m pythonlean.textcert --check
	python -m pythonlean.laws --check
	python -m pythonlean.loopcert --check
	python -m pythonlean.elaboration --check
	python -m pythonlean.textchecks
	python -m pythonlean.synthbench
	python -m pythonlean.names --check
	python -m pythonlean.effect_checks
	python -B comparison/independent.py
	python -m pythonlean.compet_audit

transfer:
	python -m pythonlean.panel
	python -m pythonlean.transfer dev --check
	python -m pythonlean.transfer eval --check
	python -m pythonlean.transfer humaneval --check

.PHONY: ledger
ledger:
	lake build PyLean.Ledger PyLean.Hybrid
	python -m pythonlean.ledger
	cmp results/ledger/counts.json artifacts/ledger/counts.json

.PHONY: bounds
bounds:
	lake build PyLean.Makespan
	python -m pythonlean.makespan
	cmp results/ledger/bounds.json artifacts/ledger/bounds.json
