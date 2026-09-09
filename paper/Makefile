# Build the paper.  `make` -> main.pdf ; `make clean` removes intermediates and keeps main.pdf.
all: main.pdf

main.pdf: main.tex macros.tex references.bib $(wildcard sections/*.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

clean:
	latexmk -c
	rm -f build.log main.run.xml

.PHONY: all clean
