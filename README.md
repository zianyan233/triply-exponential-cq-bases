# Triply exponential bases of most-general fitting conjunctive queries

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25144034.svg)](https://doi.org/10.5281/zenodo.25144034)

[Preprint (PDF)](paper/main.pdf) · [Source](paper/main.tex) · [Lean proof](lean/TreeBasis.lean) · [Exact tests](verification/check.py) · [Scope and proof audit](AUDIT.md) · [Independent reproducibility review](REVIEW.md)

**Independent improvement of a bound, not a claim to resolve a named author conjecture.**

A basis must cover every fitting query by containment. How many distinct members does it take, even if redundant queries can be eliminated?

For each integer `k ≥ 0`, put `L = 8·2^k − 5`. The minimum is **exactly `2^(2^L)`** on an explicit family. The same count holds for every inclusion-minimal basis and for the number of weakly most-general equivalence classes.

| Query class | Schema | Input facts |
| --- | --- | ---: |
| Unary tree CQs (both orientations) | 4 unary, 2 binary | 14k² + 37k + 112 |
| All unary CQs | 4 unary, 2 binary | 14k² + 37k + 112 |
| All Boolean CQs | 5 unary, 2 binary | 14k² + 38k + 114 |

There are `k+1` positives and one fixed seven-element negative. A product of bit automata dictates the length and roles of a path. The negative forces binary branching along this path. Choosing either of two colors independently at each leaf gives the entire basis.

This sharpens the **number of members** lower bound in [ten Cate, Dalmau, Funk and Lutz, Theorem 3.42](https://arxiv.org/pdf/2206.05080v3#page=31) and attains the tower height permitted by their basis construction bounds ([Theorem 3.32, p. 26](https://arxiv.org/pdf/2206.05080v3#page=26) and [Theorem 5.32, p. 51](https://arxiv.org/pdf/2206.05080v3#page=51)). It does not give a time lower bound for deciding existence, or rule out compressed output. A single query's size and the number of necessary queries are different problems. This document describes an independent preprint, not an article published by the source journal.

## Reproduce

Use Python 3.10 or later, Lean 4.33.1 and the matching Mathlib version. No third-party Python libraries are required. Run with assertions enabled. The seeded supplement uses CPython’s pseudorandom generator; if its implementation changes, compare the assertions rather than exact sample counts.

```sh
sha256sum -c SHA256SUMS
python3 verification/check.py > observed.txt
diff -u verification/expected.txt observed.txt
python3 verification/independent.py > observed-independent.txt
diff -u verification/independent.txt observed-independent.txt
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true lean/TreeBasis.lean > observed-axioms.txt
diff -u verification/axioms.txt observed-axioms.txt
```

The main endpoint is `ClockTree.BasisCase.conclusion`. The standalone development has 115 theorem reports, with no dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The finite integer checks exercise the constructions separately; the proof is for all parameters.

Run `pdflatex main.tex` twice in `paper/` to rebuild the manuscript. Source and verification files are provided under the [MIT license](LICENSE).
