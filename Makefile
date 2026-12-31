export LEAN_NUM_THREADS ?= 2

.PHONY: lean audit comparator lean-replay note
lean:
	test -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib || lake exe cache get
	lake build
	$(MAKE) audit

audit:
	bash tools/audit.sh

comparator:
	bash tools/comparator.sh

lean-replay:
	bash tools/lean_replay/replay.sh

note:
	cd note && SOURCE_DATE_EPOCH=0 $(or $(TECTONIC),tectonic) -Z deterministic-mode limiting-law.tex
