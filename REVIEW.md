# Independent reproducibility check

**Passed within the stated scope.** This was a separate technical check of the proof and executable files, not journal peer review or an endorsement by the original authors. The manuscript, Lean source, original integer test and their expected outputs are unchanged from the reviewed package. This release adds the independent checker, reference output and review documentation.

## Claim and scope

The [v3 Theorem 3.42](https://arxiv.org/pdf/2206.05080v3#page=31) and [PODS Theorem 3.27](https://doi.org/10.1145/3584372.3588655) lower bounds concern a doubly exponential number of queries. [Theorem 3.32](https://arxiv.org/pdf/2206.05080v3#page=26) and [Theorem 5.32](https://arxiv.org/pdf/2206.05080v3#page=51) bound the size of each member of a suitable basis, assuming one exists. This preprint improves the cardinality lower bound: log₂ log₂ log₂ M = log₂(8·2^k−5) has order √N, not N. This is not a decision lower bound or the resolution of a named author conjecture.

## Mathematical cross-check

Definitions 3.8–3.9 use answer inclusion q ⊆ b. Whichever representative
b of a basis is selected to cover Qσ, a coloring τ with b ⊆ Qτ exists.
The forced addresses give τ=σ. Thus each equivalence class of a maximal
fit needs a distinct member. Selecting one per class preserves coverage;
an arbitrary redundant basis need not have the exact cardinality M.
A stricter fitting CQ can itself be contained in many of the maximal Qσ. A nonunique representative in the test output means that several colors can cover a stricter fit, not that two different maximal classes coincide.

The cycle-free implication is not needed on arbitrary queries. For any
canonical X mapping to the positive product, no edge enters a mark. The
negative obstruction then gives a mark with a derivably good child. The
least fixed point (finite proof tree) suffices even if X cycles, and
successor tags and terminal colors are forced along each path. The map
is from Qσ into X, not conversely. All required canonical variables are
active, including the answer/root. In the Boolean case a diagram with no
marks maps constantly to the full-label looped pass; one containing many
marks permits simultaneous apex assignment when appropriate. An empty
Boolean CQ is consequently never a fit. Full unary and Boolean models
are distinguished by exact singleton versus arbitrary markings, including
in testing entailment. Active-domain restrictions can be imposed with
graph_capacity because both candidates and separating tests are active.
A Finset representation can collapse syntactic duplicates; they are
semantically equivalent and thus irrelevant to lower bounds and absent in
any irredundant basis.

## Counts and replay

The positive fact count is (k+1)(8(k+2)+4)+6(k+1)^2−2(k+1)−k.
The negative has 20 unary and 68 binary facts; adding Root across k+2
examples contributes k+2. Disjoint point names ensure example-set sums.
The counter length counts the first step separately. Fresh replay Lean
4.33.1 with warnings as errors 10.775s, 115 axiom probes matched; packaged
Python 1.548s, exact output matched. Separate check: [independent.py](verification/independent.py),
8.579s exit 0, including all product edges k=0..3, not just synchronized
ones; 262144 two-node double-role diagrams with arbitrary unary marks;
65536 direct canonical test pairs; 1200 fused query variants with extra
marks and disconnected parts. These tests stress the proof but do not
replace it.

## Reviewed materials

SHA-256 fingerprints:

- [Full text v3](https://arxiv.org/pdf/2206.05080v3): `31188050c9153b6ee9d24332e1221d7864af52a2a32d8e9ebccaba09ee8c6433`.
- [PODS 2023 UvA-DARE copy](https://pure.uva.nl/ws/files/150360934/3584372.3588655.pdf), as consulted (the repository cover sheet may vary by download): `4f5118d6f23089bcbddda3033992b617fc5db204b675963d95ad4f7098c1a374`.
- [Lean source](lean/TreeBasis.lean): `0faa96fd802ed0d79e65371454913b7269972aa9db5379d84bd042f54c7567d6`.
- [Independent checker](verification/independent.py): `69900015567b77cb1908ac85cde380f225e2e5e6d2d02ec72787bdd8db2695d3`.

The original and independent checks are separate implementations. The independent checker enumerates complete product edges, compares homomorphism existence by direct finite domain pruning and backtracking, and tests the canonical presentations themselves. Its final 1,200 quotient trials use a fixed pseudorandom seed rather than an exhaustive quotient enumeration.
