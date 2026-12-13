# Independent adversarial audit: 35b8bcb1ce7ed41166f16e325324e6773f8a15cb18e5ea840157ee1268d9b793

The original working release was not used. A new extraction of 400,541 bytes
of compressed input has a passing 17-entry SHA256SUMS. The proof reviewed
is the printed preprint, not a claim that all of the following is formalized.

## Paper-level checks

- arXiv v3 SHA 31188050…c6433, p.6 and §§3.3 and 5, and v2 SHA
  a91166fb…c9015 / PODS SHA 4f5118d6…1a374. The v3 duality
  Proposition 3.29 and Theorem 3.30(2), pp.24–25 and Appendix B are the
  relevant versions, cf. v2 Prop.3.15 and Theorem 3.16(2). The latter
  applies to a *finite* right family D of data examples of the right arity
  and a data example p, requiring a finite left family relative to p. It
  supplies individual left members singly exponential in polynomial functions
  of the explicit D and p. An invalid unary product point is set aside at
  line 78 because no safe query could hold. If the input is empty on the
  positive side the full one-point example works. Restrict the full tuple
  product to active values for the theorem; this does not increase its fact
  count. A dual left member f actually selected for a fitting canonical X has
  f→X→p, and f→f then rules out f→D. This proves the required containment
  direction at line 94 without assuming all returned left members fit.
  Empty negative families and zero-fact Boolean examples have separate
  trivial bounds. Unrestricted disconnected queries never use the negative
  union test. Theorems 3.32, 5.32 and 5.37 concern member size, not tight
  fixed-schema cardinality. The older Boolean height example in 3.42 does
  not claim these rates.
- The semantics in v3 Definitions 3.8–3.9 agree with lines 34–38,73:
  cardinality after removing redundancy counts precisely the maximal
  equivalence classes. A minimal basis need not agree syntactically. All
  three lower bounds transfer to the three corresponding upper-bound classes.
  Four unary labels, two edge symbols; Boolean adds a fifth unary predicate.
  These are fixed for a row, not one identical signature across all three.
- Lines 101–156: distinct negative marks must not be glued. At a fixed
  root accepting a cut and a fixed positive point, the antecedent test is
  closed under conjunction and contains top. If no single negative root
  covers the test, conjoining one counterterm per negative root witnesses
  failure. With an actual negative present the conjunction cannot be the
  empty query. At d=0 a modal subtree requires only the positive and full
  negative simulation check, not a corresponding edge at the cut point.
  At d+1 the quantifier order is universal over both positive and cut
  successors, existential over the full successor. Positive and inverse
  roles both survive. A strict step adds a triple; even starting from the
  empty set there are at most p₀m² strict steps. A depth-d representative's
  homomorphism into a covered tree cannot travel farther than d, including
  walks that turn back. Retaining one failed atom/modality per negative
  point, not only per root, gives the claimed one-sided implication plus
  exact D-profile; no preservation of arbitrary other positive failures
  is needed. m=0 is handled separately. Since log M=O(H), the recurrence
  C_d ≤ 2^((5(m+1))^(d+1)) at d=K=2^O(H) costs three exponentials, not four.
- Lines 65–96: repeated isomorphic positive examples may be dropped before
  packing without losing fits. Three name bits distinguish 6 or 7 symbols;
  an m-fact active domain has at most 2m elements, with one extra point
  occurrence in unary. A short file 2m<r satisfies 2m+1≤r, giving the
  claimed bound even at a length jump. The 3-symbol padding is injective;
  log products sum over files. Minimizing the two budgets with the respective
  choices of r gives G and F; substituting N=Θ(n/log n) only applies to the
  separately named globally charged encoding.
- Lines 161–230: the set checker intersects digit constraints across the
  entire q-pass block, not each pass separately. Empty masks cannot recover.
  Registers borrow the digit only at zero and turn exactly q times. The
  lexicographic first mismatch comparator latches until close. The last
  address is an actual guard against g outside the k-prefix, even when all
  digits are full. Binary parsing is unique, and incomplete terminal counts
  and overflow cannot accept. There are q checkers, k registers; k need not
  be a power. Taking q least with q^q≥s gives q=Θ(log s/loglog s), hence
  q⁵2^q=s^o(1). The per-register second cost O(q log q) is essential.
  k=ceil((s+1)/log q) ≤ s for large s and q^k−1≥2^s. Monotonicity in an
  at-most budget lets an arbitrary sufficiently large integer budget be
  filled to within fixed factors *after* three logarithms.
- Lines 234–284: no edge can enter a marked point of a fitting canonical
  example because such an edge cannot map to a positive. The least good set
  therefore splits the nonmapping case even with multiple or no Boolean marks.
  The witness edge out of the mark must go to the automata starts. Each
  derivation branch reaches a terminal color and hence the unique common
  word, regardless of other product cycles. The cover homomorphism is from
  the color query to the arbitrary fit, not the reverse. The unique mark and
  tagged addresses in that query's canonical model force its own coloring.
  One fixed seven-point negative costs 88 facts, or 89 with the Boolean mark.
  The bound is 2^(2^d) members at depth d, hence at least tow_3(s).
  It does not assert a line-shaped product. The proof uses tree instances
  for unrestricted lower bounds but separate upper arguments.

## Independent exact tests

independent.py does not import the package. Simulating a synchronous product
with a levelled cut frame (allowing both upward and downward transitions)
reproduced 20,251 triple tests and 18,753 root-set tests in 4,297 frame pairs;
734 successful cases need a different negative root for at least one cut
point. It checked 2,648 counter states at radices 2,3,4,5,8 with 19,532
target comparison classes (one representative for the entire out-of-range
tail, not billions of enumerated addresses), all 66,064 repeated binary
payload masks at q=2,3,4, and 319,600 small-file/large-file inequalities.
All seven independently recomputed positive-and-negative fact and local-bit
budgets agree with packet.txt. The first draft of the *audit* harness
erroneously tried the non-address 2² at q=2,k=4 as an actual address, caught
by its own guard and corrected to compare only valid addresses and to omit
the nonexistent tail; the packaged scripts have not been edited.

## Reproduction verdict: PASS

Cold single-worker replay (Lean 4.33.1 -j1 -DwarningAsError=true with
preinstalled Mathlib 4.33.1 imports) exited 0 in 331.879 s elapsed under
I/O contention. All 174 theorem declarations are probed, output identical,
axioms a subset of propext, Classical.choice, Quot.sound. Three packaged
scripts ran sequentially in 12.721 s with byte-identical expected logs.
All 17 SHA entries pass again after the replay. No blocking issue found.
Do not represent this as proof of the precise multiplicative cardinality,
of an existence decision-time bound, or of fully formalized big-O estimates.
