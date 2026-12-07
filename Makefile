PAPER := letac-unfair-dice
BUILD ?= .build
PROOF_INPUTS := checks/README.md $(wildcard checks/*.py checks/covers/*.json checks/proofs/*.prf.gz)
PROOF_ZIP := output/pdf/letac-proofs-v1.zip
export SOURCE_DATE_EPOCH := 1796644800
export FORCE_SOURCE_DATE := 1
export TZ := UTC

.PHONY: all
all: output/pdf/$(PAPER).pdf $(PROOF_ZIP)

output/pdf/$(PAPER).pdf: paper/$(PAPER).tex $(wildcard paper/*.tex) Makefile
	mkdir -p "$(BUILD)" output/pdf
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$(BUILD)" "$<"
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$(BUILD)" "$<"
	cp "$(BUILD)/$(PAPER).pdf" "$@"

$(PROOF_ZIP): $(PROOF_INPUTS) tools/pack_proofs.py Makefile
	mkdir -p "$(@D)"
	python3 tools/pack_proofs.py "$@.tmp" $(PROOF_INPUTS)
	mv "$@.tmp" "$@"
