# From Python to Scheduling Guarantees

[Read the paper](Python-Lean-Transfer.pdf) · [Evidence browser](https://anrgusc.github.io/python-lean/) · [Experiment snapshot](https://github.com/ANRGUSC/python-lean/tree/a6d364c33a769a59ebd19b3526db53ac1fbc9947)

Build from the repository root with pdfLaTeX and TeX Live including the recommended fonts, extra LaTeX packages and TikZ.

```sh
mkdir -p results/paper
pdflatex -output-directory=results/paper -interaction=nonstopmode -halt-on-error paper/Python-Lean-Transfer.tex
pdflatex -output-directory=results/paper -interaction=nonstopmode -halt-on-error paper/Python-Lean-Transfer.tex
```

The [paper workflow](../.github/workflows/paper.yml) runs pdfLaTeX twice and checks citations, overfull lines, the page count and key sections. It publishes the build and log. The timeline is vector artwork defined in the source. No external images or bibliography files are required. The paper is a snapshot. For the matched contracts and complete PastaLean run, see [the comparison record](../docs/competitors.md) and [the full backend job](https://github.com/ANRGUSC/python-lean/actions/runs/50033259327/job/154236206297).
