# LaTeX sources

Start at [the master](direct_sums.tex) or [browse papers by topic](../pdf/README.md). Each companion paper uses the same filename stem here and in [the PDF folder](../pdf/). Both editions of the report share the master. The original COLT paper is provided as a PDF.

To recompile a single paper with `latexmk`, run these commands from the repository root, replacing `graph_grid` with the desired stem.

```sh
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build tex/graph_grid.tex
cp build/graph_grid.pdf pdf/graph_grid.pdf
```

After changing the master or a companion paper, rebuild both reports and the linked paper index from the repository root.

```sh
python3 build_direct_sums.py
```

The [project guide](../README.md) lists the required tools and explains how to add a paper to the catalogue.
