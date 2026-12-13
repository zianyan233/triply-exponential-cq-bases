# Sharp growth of bases of most-general fitting conjunctive queries

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25145574.svg)](https://doi.org/10.5281/zenodo.25145574) · [Version 1](https://doi.org/10.5281/zenodo.25144034)

[Preprint (PDF)](paper/main.pdf) · [Source](paper/main.tex) · [Lean core](lean/Sharp.lean) · [Exact checks](verification/) · [Scope and proof audit](AUDIT.md) · [Independent review](REVIEW.md)

**Question.** Given positive and negative examples, how many fitting queries does it take to cover every fit by containment? The answer counts distinct queries, not atoms in one query.

Consider the worst minimum over samples **admitting a finite basis** and of size **at most the stated budget**. Write B for this maximum. In each row below the same estimates hold:

| Class | Fixed schema | log₂ log₂ log₂ B, N facts | log₂ log₂ log₂ B, n bits |
|---|---|---|---|
| Unary tree CQs, both directions | 4 unary, 2 binary | Θ(N (log log N)² / log N) | Θ(n log log n / log n) |
| All unary CQs | 4 unary, 2 binary | same | same |
| All Boolean CQs | 5 unary, 2 binary | same | same |

The upper bounds allow arbitrary negative samples. A single seven-point negative example suffices to attain the order in every row. The bit column uses explicit, locally numbered fact lists, not identifiers uniformly charged across an entire dataset. The exact format and the uniform-width conversion are in Section 1.

**Problem source:** [JACM author version v3, §3.3 and §5](https://arxiv.org/pdf/2206.05080v3#page=24), including relative duality and prior basis bounds.

## What changes

The [earlier construction](https://github.com/zianyan233/triply-exponential-cq-bases/tree/v1.0.0) established the tower height but only a square-root lower bound after three logarithms. This paper matches the new upper and lower bounds up to a constant factor **after three logarithms**, not before them. It is an independent quantitative sharpening, not an answer to a named conjecture.

* A triple of points suffices to check whether a uniform cut of every fitting tree still fits. A finite catalogue then compresses the cut by retaining one failure per negative point.
* Small binary automata recognize a single long common word. Each packet selects the first digit that is not full, updating it and its lower digits in one sweep. The last register blocks spurious wraparound.
* The word determines the roles along each branch of a tree. A seven-point negative forces branching, and different leaf colorings are incomparable. A line-shaped product is unnecessary.

## Reproduce

Use Lean 4 and Mathlib v4.33.1, and Python 3.10 or later. The integer tests have no third-party dependencies. From the repository root:

```sh
sha256sum -c SHA256SUMS
for check in packet colors frontier; do
  python3 verification/$check.py > "$check.log" && diff -u "verification/$check.txt" "$check.log" || exit 1
done
lake update
lake exe cache get
lake env lean -DwarningAsError=true -j1 lean/Sharp.lean > kernel.log
diff -u verification/axioms.txt kernel.log
```

[Audit](AUDIT.md) lists the precise formal statements, the imported mathematical result and the steps that are paper arguments. The algorithms in the verification directory enumerate finite regressions; the general proofs do not rest on those samples.

## Citation

Yuanhongde Wang. *Sharp growth of bases of most-general fitting conjunctive queries.* Preprint, 2026. See [CITATION.cff](CITATION.cff). Materials distributed under the [MIT license](LICENSE).
