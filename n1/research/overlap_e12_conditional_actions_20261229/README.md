# Separate weak actions on overlap measurements

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Ray proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/46622d59faa4cd044486d96bc945b4dd98f239e8).

## Result

When two elementary expressions agree beside every allowed
complement, do the gauge and gluino parts still agree
**separately** after variation? [Descent](descent.md) proves
this on the joint measured classes defined there. The
current identity alone gives one linear combination. A
change of clover scale gives a second relation. The proof
recovers that change from products of the original measurements,
including when the covariance is singular or hidden by the
observation graph.

Work on the same fitted massless adjoint Majorana half-overlap,
original signed division, selections and analytic inputs as in
[Replacement §1](replacement.md). The inputs include the
[fixed-anchor proof](../overlap_e12_individual_fermion_rays_20261229/action.md)
integrated in [PR 1532](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1532).
The main revision for this work includes that integration,
[shown here](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b4946f035224a06edc926a97a777b2bd4f3238fd).
The statements are conditional on the cited estimates.
They retain all saturations, the actual shared links and
births, and the unprojected exterior output.

### Argument

1. [Replacement](replacement.md) gives each operation by
   actual unvaried products to the inverse sixtieth power
   of the running parameter. On six-run clovers and
   ordinary letters the two odd substitutions are
   $H\mapsto E$ and $Y\mapsto H$ with the specified spin
   factors. Their normalized combination is
   $2d_N(\kappa D_H+D_Y)$. Its mean is zero on a whole
   word up to the comparison error.
2. [Probes](probes.md) appends pairs of signed clover
   rows on the same lattice. Their wanted Gram entries
   are exact. Other contractions cost an inverse square
   of the minimum fine side. A finite polynomial of the
   Gram matrix then changes the clover variance without
   taking an inverse. Its bound on arbitrary other rows
   is uniform in the order, rank and number of probes.
3. [Descent](descent.md) uses that uniformity for
   completed words, and the rescalings by two and one
   half to separate the two actions. It transports them
   through the physical source and scalar changes on
   the retained spectators.
4. [Roots](roots.md) proves that the full root diagonal
   plus at most $K$ roots per row off the diagonal suffice
   in variation to $O(\sqrt{(1+\log K)/K})$ for tree
   rows and $O(1/\sqrt K)$ for the aligned extra paths.
   The tree logarithm is sharp in the maximum root mass
   bound. A two-plane example retains a shared rotation
   even on shrinking cells.
5. [Graphs](graphs.md) gives a finite moment criterion for
   variation convergence on any fixed resolved graph,
   with subsequence compactness for countably many
   changing families. Diffuse rows have an explicit
   common-root test on the original sequence.
6. [Internal contacts](trace.md) treats varying sums of
   bounded cost without a uniform tail condition.
   On weakly null sums the two actions vanish separately
   exactly when one mixed contraction within the sum
   vanishes weakly. An average on disjoint shrinking
   cells has nonzero limiting variations of opposite
   charged signs.

A bounded Borel reading is a dual test. The result acts on
the elementary measurements on the same conditional law.
A derivative of the conditional draw itself and comparison
of microscopic physical marks through the retained prescription
remain separate. There is no full E12.2 or grade claim.

## Verification

Use the sibling [project](../mass_gap_formal_20261227/lakefile.toml)
with the pinned [toolchain](../mass_gap_formal_20261227/lean-toolchain)
and [dependencies](../mass_gap_formal_20261227/lake-manifest.json)
built there. From this directory run

```bash
python3 -I -B -W error -u verify.py
```

[The verifier](verify.py) checks the 22 Git inputs of
[sources.txt](sources.txt), the proof links and the declaration
inventory. Use `--sources-only`, `--finite-only` or `--lean-only`
for a selected pass.

- [Root tests](check_roots.py) cover 344 row pairs, 4,128
  band estimates, 16,660 terms after restriction, 40 sharp
  depths, 12,288 sign sums and 400 endpoint pairings.
- [Graph tests](check_graphs.py) use the finite cube
  rotation group for 13,824 assignments, 576 conditional
  densities and 100 tensor moments. A second-degree
  example fails the first-degree test as intended.
- [Filter tests](check_filter.py) cover 108 restrictions,
  including 48 singular ones, 324 filters and 27,216
  polynomial readings, including 14,364 with outside
  rows. Three controls test the Wick and order factors.
- [Split tests](check_split.py) compare 5,748 individual
  marks on 1,028 words and check 104,240 simultaneous
  masks and 3,084 rescalings in dual spin bases. They
  also check 6,708 splits, including 590 internal hits
  beside a nonempty complement.

Lean 4.19.0 checks eleven modules at trust zero with 64 axiom
reports, repeated from one fresh import. Only propositional
extensionality, classical choice and quotient soundness
are allowed. The modules prove the quadratic and Gram
bounds, finite sign selection and orthogonality, spectral
filter bounds and a second real Hilbert space argument,
probe reconstruction and the separation of invariant
subspaces. [InternalContact.lean](InternalContact.lean)
checks the paired transpose and its null criterion.
The gauge-integral application, Gaussian identities, weak
operator and limit arguments are written proofs.
Independent review pending.
