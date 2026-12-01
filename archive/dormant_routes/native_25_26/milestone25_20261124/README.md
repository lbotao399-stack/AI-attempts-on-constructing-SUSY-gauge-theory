# Two completed obligations on the native N=1 SU(2) routes

**24 November 2026. Milestone map 1.0.0, unchanged: 75 milestones, 100 points.**

This contribution closes **C10** and **E06**, one point each, separately
for the original native regulator and the four-corner gauge-action variant.
The proofs use each route's complete gauge and Majorana source functional.
No Wilson result is transferred to them.

| Route | Previous assessment | C10 | E06 | New assessment |
|---|---:|---:|---:|---:|
| Native original | 22 | +1 | +1 | **24** |
| Native four-corner | 23 | +1 | +1 | **25** |
| Wilson–Majorana | 15 | 0 | 0 | **15** |

The baseline is the published
[milestone-map commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f28f8c2330bbc645c7caf64e675ca1ac15dad94a).
The [canonical ledger](../../milestones/ledger.json) pins this proof
contribution in a subsequent commit and computes the updated score.
The two points come from new proofs, with no changes to weights,
acceptance criteria, routes, or dependencies.

## What has actually been established

The finite regulator defines a gauge integral with a complete fermionic
source polynomial. Its existence alone does not control what happens
as the lattice spacing is removed. The next task is to integrate one
scale while keeping every source and every induced interaction, and to
write precisely the symmetry identity that this same measure satisfies.
These are the two obligations addressed here.

### C10: a norm for the complete density and its sources

[The norm theorem](joint_density_norm.md) fixes a norm before defining
its integration bounds. It contains all spin and color entries, every
fermion degree, the full gauge dependence, and arbitrary finite sources.
The exact physical block includes the full Grassmann integral and the
conditional Haar integral. Neither a physical propagator inverse nor a
division by a physical vacuum coefficient is used.

The contact Gaussian used to express the norm is exactly invariant under
the existing physical blocking kernel. Its full conditional covariance
has scalar factors between one third and one half; no old field is
discarded. The retained mean has operator norm one divided by the square
root of three. The fixed exterior radius two consequently works at
every step because

$$
\frac{2}{\sqrt3}+\frac1{\sqrt2}
<\frac65+\frac34=\frac{39}{20}<2.
$$

The complete blocking operator therefore has norm at most one. The
actual native massless density is in this domain: its site operator
satisfies the exact Ginsparg–Wilson norm identity, giving the explicit
input bound in equation (12c), including the heat weight. The quadratic
form stays intact even at a zero of its physical Pfaffian.

This result has an explicit limitation. Its density bound is exponential
in the original number of fine sites. Reexpressing that bound per coarse
site multiplies its exponent coefficient by **81** at each step. It
therefore does not supply a uniform continuum limit. The accompanying
local polymer theorem has a genuine smallness hypothesis; the native
massless free Gaussian is not assumed to satisfy it. Constructing the
critical local induction domain and controlling the actual gauge
integration remain C11 and C12.

The [independent norm review](density_norm_scope_review.md) checks this
boundary against the unchanged C10 statement. It also records the
source-radius clarification needed to obtain the physical rescaling
estimate.

### E06: one exact supersymmetry Ward defect for all physical sources

[The Ward proof](regulated_ward_functional.md) gives an odd transformation
with the full untwisted supersymmetry parameter and derives one explicit
defect functional, equation (17), for every finite smooth physical
source polynomial. It includes the gauge action, gapped heat weight,
site action, all conditional fine contractions, the odd coefficient
divergence, moving bundle and averaging maps, source derivatives,
positive-mass term, and admissibility collar.

The massless passage uses complete source minors, so saturated
coefficients survive where the vacuum coefficient vanishes. Both
native gauge actions are treated separately with their own partition
functions.

Independent review caught an incorrect relative sign in the first
draft. With a commuting spinor parameter and the odd variation
parameter on the left, the gauge variation has the positive sign and
the fermion variation the negative sign shown in equation (4). The
mixed continuum action variations then cancel exactly. The matching
algebraic-square convention in `supercurrent_channels.md` Section 7 is
corrected in the same contribution. Its zero-expectation conclusion
and the previously credited current/source results are unchanged.

The [independent Ward review](ward_independent_review.md) and
[root scope review](ward_scope_review.md) record the correction and the
complete acceptance check. The defect remains present. Proving that
its renormalized limit vanishes is E07 and later work; no conserved
quantum current or supercharge algebra is obtained here.

## Additional result that earns no point

[The complete quartic calculation](quartic_analysis.md) separates the
fourth coefficient of the density from the connected fourth coefficient
of its logarithm. Under the correct lifted conditional gauge law, its
complete leading weak-coupling kernel has a rooted exponential bound
at the coarse identity. The finite-coupling remainder and general
coarse backgrounds remain uncontrolled, so **C07 stays partial**.

The physical Pfaffian changes the leading conditional law. Its exact
Gaussian mean-covariance multiplier is **3/2**. The resulting long-range
correction explains why that law cannot be substituted for the lifted
law defining the action vertex. The note states the order of limits
and does not infer a theorem along the physical running trajectory.

## Current allocation on the four-corner route

| Proof category | Complete | Remaining | Budget |
|---|---:|---:|---:|
| Finite regulator | 10 | 0 | 10 |
| Physical source and positivity interface | 1 | 9 | 10 |
| Uniform ultraviolet construction | 8 | 17 | 25 |
| Interacting continuum theory | 0 | 20 | 20 |
| Renormalized supersymmetry identities | 6 | 14 | 20 |
| Supercharges, algebra, and vacuum | 0 | 15 | 15 |
| **Total** | **25** | **75** | **100** |

These are declared weights of proof obligations, not an estimate of
elapsed research time, success probability, or the length of a future
complete proof. The reviewed proof contributions are still in open
pull requests. At the assessed main commit alone, the native totals
remain 20 and 21, and Wilson remains zero.

## Next concrete work packets

1. **C11, native four-corner:** keep the massless quadratic and
   weak-coupling gauge backgrounds exactly, then establish a local
   interaction domain and an actual conditional gauge-integration
   estimate for the full density and marked sources. State every
   volume and step constant. The contact-reference smallness condition
   cannot be assumed for the input.
2. **C07, native four-corner:** prove the full conditional covariance
   bound for separated Dirac responses under the lifted law, or an
   equivalent connected-source bound. Control its finite-coupling
   remainder and the complementary coarse backgrounds in the same
   rooted norm.
3. **C14 and E07:** control the retained physical low-energy source
   functional and the complete defect (17), including the physically
   growing curvature rows, the boundary collar, and normalization.
   A local fine gap or a fixed-volume weak-coupling limit does not
   supply these conclusions.

Main advanced to
[`0680103e15cc6f5703fedf3ab9899c3a4b94a151`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0680103e15cc6f5703fedf3ab9899c3a4b94a151)
during this work. Its new source results are incorporated and assessed
in [the upstream scope note](upstream_scope.md). They strengthen
partial inputs without contributing either of the two points above.

## Reproduce the exact calculations

Run from the repository root with Python and SymPy installed:

```sh
python -I -B n1/research/milestone25_20261124/verify_joint_density_norm.py
python -I -B n1/research/milestone25_20261124/verify_regulated_ward.py
python -I -B n1/research/milestone25_20261124/verify_continuum_sign.py
python -I -B n1/research/milestone25_20261124/verify_quartic_obstruction.py
python -I -B n1/supercurrent_channels.py
python -I -B n1/milestones/manage.py check
```

The programs certify their finite algebraic calculations. The
dimension-independent inequalities and fixed-cutoff analytic passage
are the mathematical arguments in the proof notes. Internal independent
review is recorded; external refereeing and formal proof checking are
not claimed.
