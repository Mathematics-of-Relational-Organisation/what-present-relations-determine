PYTHON ?= python3
RUN = $(PYTHON) -B
SHELL = /bin/sh

.PHONY: help check check-files verify lean lean-check audit audit-update focused examples pdf figures index check-index hashes

help:
	@echo 'make check-files    verify the distributed files and proof source hashes'
	@echo 'make check          check files, indexes, examples, build, audit and replay'
	@echo 'make pdf            rebuild figures, PDF and indexes after editing'
	@echo 'make audit-update   rebuild and replace the audit record after review'
	@echo 'make hashes         record the final local files after review'

check-files:
	$(RUN) tools/release.py
	$(RUN) tools/verify.py --sources

check-index:
	$(RUN) tools/index.py

examples:
	@if test -f examples/binary_data/check_binary_data.py; then $(RUN) examples/binary_data/check_binary_data.py; fi
	@if test -f examples/checks.py; then $(RUN) examples/checks.py; fi
	@if test -f tools/current.py; then $(RUN) tools/current.py; fi

lean:
	@set -e; deps=$$($(RUN) -c 'import json; print(" ".join(json.load(open("book.json"))["requires"]))'); \
	for dep in $$deps; do (cd "../$$dep/lean" && lake build); done; \
	cd lean && lake build

focused: lean
	@set -e; cd lean; for tool in ../tools/*.lean; do \
		if test "$$tool" != "../tools/Replay.lean"; then lake env lean -R ../tools "$$tool"; fi; done

audit: lean
	$(RUN) tools/verify.py

audit-update: focused
	$(RUN) tools/verify.py --write

lean-check: focused audit
verify: lean-check
check: check-files check-index examples lean-check

figures:
	$(RUN) tools/book.py --figures-only

pdf:
	$(RUN) tools/book.py
	$(RUN) tools/index.py --write

index:
	$(RUN) tools/index.py --write

hashes:
	$(RUN) tools/verify.py --sources
	$(RUN) tools/index.py
	$(RUN) tools/release.py --write
