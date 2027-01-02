# Lean verification

Formal verification is a separate project goal, not a fourth regulator route or a change to scientific scores. Start with finite-cutoff lemmas stated independently of any open continuum claim.

| Stage | Target | Status |
|---|---|---|
| 1 | Finite Ward-kernel truncation: restore the zero constant-field moment by compensating the removed coefficients at the origin. | Kernel-checked over finite integer coefficients |
| 2 | Formalize the norm estimate for the compensation and the finite lattice shell-counting bound behind the truncation error. | Planned |
| 3 | Formalize a specified sampled Majorana equation-of-motion insertion, including the contact term and singular kinetic matrices. | Generic integer shear and fixtures checked; physical specialization open |

The pilot also checks the exact centered-tail formula and the bound by twice the signal bound times the sum of absolute omitted coefficients. This is a scalar integer model, not yet the real multilinear Ward kernel.

The pilot is motivated by [the compact-lattice cubic Ward kernel](../n1/quartic_compatibility.md#11-norms-of-the-cubic-supersymmetry-variation-on-the-compact-lattice). Zero sum of the input kernel is an input hypothesis, not a consequence of the pilot. Finite algebra does not certify its physical identification, kernel decay, volume uniformity, or the full quantum Ward identity.

## Acceptance

- Pin the Lean toolchain and any library revisions. Record the exact check command.
- State the theorem, match it to the exact source lemma, and list unformalized physical assumptions.
- Accept no placeholders or custom axioms. Record `#print axioms` for the stated result and review the listed dependencies.
- Distinguish planned, formalized but unchecked, and kernel-checked statements. A successful Lean run certifies the formal statement, not its interpretation or an entire milestone.

## One project for the foundations and XuGap

The [XuGap toolchain](../n1/research/mass_gap_formal_20261227/lean-toolchain) selects
Lean 4.19.0 for both source directories. The [Lake project](../n1/research/mass_gap_formal_20261227/lakefile.toml)
imports `MassGapBootstrap` and `ChiralRootDescent` from here.
From the repository root, run the foundations alone with

```sh
python3 -I -B lean/verify_lean_suite.py
```

The joint check also needs the pinned Mathlib packages and XuGap objects.
In a fresh checkout with Elan installed, run

```sh
(cd n1/research/mass_gap_formal_20261227 && lake exe cache get && lake build XuGap)
python3 -I -B lean/verify_lean_suite.py --joint
```

The runner builds all 21 foundation modules at trust level zero in a private
directory and checks the requested axiom reports. In joint mode it checks
the XuGap evidence inputs and module blobs, then imports the foundations
and `XuGap` together on the Lake search path. The two axiom reports from this
import cover `WardTruncation.centered_error_bound` and the conditional
`XuGap.MultipletChart.gap_from_continuum`. This tests compatibility with an
existing XuGap build. Use the [XuGap verifier](../n1/research/mass_gap_formal_20261227/verify.py)
for a fresh proof replay. The [4.32 port](../formal/README.md) has its own
upstream assembly and a separate compiler receipt.

For a fresh build of both source directories in one temporary directory,
install the pinned Mathlib packages, then run

```sh
python3 -I -B -W error lean/check_project.py
```

[The combined check](check_project.py) compiles the 21 foundations and
reuses the two shared roots in the XuGap inventory. It checks each source
pin, builds each remaining XuGap module and the umbrella with
`--trust=0`, and imports every module together. The last check compares
the original Xu proof inventory and scorecard. The existing local build
is excluded from the search path. This command leaves the November port
and its receipt unchanged. See the [joint verification record](JOINT-REPLAY.md).

## Reproduce the pilot

For individual commands below, select the shared Elan toolchain in the shell.

```sh
cd lean
export ELAN_TOOLCHAIN="$(cat ../n1/research/mass_gap_formal_20261227/lean-toolchain)"
lean --version
lean WardTruncation.lean
```

The toolchain is Lean 4.19.0 (commit `6caaee842e94`), with no Mathlib dependency. The file was checked with the pinned compiler. The three audited theorems, `corrected_sum`, `corrected_output_identity`, and `centered_error_bound`, report only `propext` and `Quot.sound`. The file also checks examples that distinguish compensated from naive truncation and show the factor two can be attained.

## Winding-density reweighting

[`WindingReweighting.lean`](WindingReweighting.lean) checks the finite weighted
variance chord, the denominator-free squared likelihood-ratio bound, and an exact
two-point equality case, over integer weights and samples. This is a second
finite-cutoff pilot. It does not formalize the compact gauge probability, the
expected-value transfer on that probability, or the winding-density construction.

For the [four-corner winding comparison at input `31d8da9`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/research/winding_density/README.md),
let `mu` be the normalized native gauge probability and let `nu` have
density `Phi / m` relative to `mu`, where `m = E_mu[Phi]`. Let `u > 0`
and `v >= u` be pointwise lower and upper bounds on `Phi`. Integrating
`(Phi - u)(v - Phi) >= 0` bounds the variance by `(v - m)(m - u)`.
The identity
`(v - u)^2 m^2 - 4uv(v - m)(m - u) = ((u + v)m - 2uv)^2`
then gives a bound of `(v - u) / (2 sqrt(uv))` on
`||Phi / m - 1||_2`. Centering any `F` in native `L^2` and applying
Cauchy–Schwarz yields
`|E_nu[F] - E_mu[F]| <= sinh(D_N / 2) SD_mu(F)`,
using `v/u <= exp(D_N)` from the source. The constant is sharp over two-point
laws: take the mass of `v` to be `u/(u+v)` and take `F` proportional to
the centered likelihood ratio. The Lean example uses endpoints 1 and 4.

The transfer is uniform in bare coupling for a fixed bound on the native
standard deviation. On any chosen sequence of probes the error tends to zero
if `sinh(D_N / 2) SD_mu(F_N)` tends to zero. In particular, polynomial growth
in the native standard deviation is enough for the exponential `D_N` in the
source. No bound on a particular probe or on a fermion-saturated insertion
measure is inferred here. This estimate neither settles reflection positivity
on the interacting trajectory nor changes any milestone score.

Run `lean WindingReweighting.lean` from this directory with the same toolchain.
The chord, gap identity and finite bound report only `propext` and `Quot.sound`;
the two-point equality example reports no axioms.

## First-moment-preserving Ward stencil

[WardFirstMoments.lean](WardFirstMoments.lean) checks that a finite tail
can be moved inside the cutoff while preserving its total coefficient
and every first coordinate moment. The corrected kernel therefore gives
exactly the same output on affine inputs, after clearing the factor
$2R$. Run `lean WardFirstMoments.lean` with the pinned toolchain.

The [analytic note](WardFirstMoments.md) proves the operator-norm rate
from the original kernel decay, gives a counterexample to dropping its
logarithm under those hypotheses alone, and explains the improved
pointwise rate on prescribed smooth inputs. Neither the analytic bounds
nor the identification with the physical action are Lean-checked.

## Sampled Majorana contact

The [finite Pfaffian contact note](WardPfaffianContact.md) derives the ordered
contact at singular or invertible kinetic matrices and includes mutual contacts
between equation-of-motion insertions. Lean checks the conditional shear lemma,
entry formulas, ordered recursion, and exact corank-four fixtures.
[PfaffianAlternation.lean](PfaffianAlternation.lean) proves the arbitrary-fuel
ordered evaluator alternates for skew pairings. With an additive pairing it
proves the single-slot shear over integer values without a rank hypothesis.
This does not formalize the physical specialization or the saturation theorem.

The [singular derivative note](PfaffianThreshold.md) isolates the two-source
link derivative at corank four. Lean checks the order-counting equality case
and two ordered-list lemmas for the leading exchange.

## Witnessed Pfaffian blocking

[PfaffianBlocking.lean](PfaffianBlocking.lean) proves that the ordered
integer-valued Pfaffian factors if trailing vectors can be shifted to
be orthogonal to the leading block. The leading list has even length.
The shifts are arbitrary integer combinations of its vectors, furnished
as witnesses. No determinant or invertibility hypothesis is used. The
generic theorem reports only `propext` and `Quot.sound`.

For an alternating block matrix `[[R,Y],[-Y^T,K]]`, the matrix-level
witness equation is `R W = -Y`. The shifted trailing block is
`K + W^T Y`. This is the analytic route to the two elimination
orders of the [sampled-source identity](../n1/fermion_refinement.md):
eliminate the site normalizer or the lifted fine kinetic block in the
same augmented array. It avoids taking an inverse of either unlifted
kinetic matrix.

Two exact corank-two finite fixtures check the corresponding ordered
Pfaffian values, after clearing the site denominator. The four-source
fixture becomes zero if its last induced contact is deleted. These
fixtures test the algebra, not reconstruction from gauge links. The
general physical matrix specialization, scalar extension beyond
integer values, and interacting-measure estimates are not formalized.

Reproduce from this directory with the pinned Lean toolchain:

```sh
lean -o WardPfaffianContact.olean WardPfaffianContact.lean
LEAN_PATH=. lean -o PfaffianAlternation.olean PfaffianAlternation.lean
LEAN_PATH=. lean -o PfaffianBlocking.olean PfaffianBlocking.lean
LEAN_PATH=. lean PfaffianScaling.lean
```

[PfaffianScaling.lean](PfaffianScaling.lean) kernel-checks the two
integer homogeneity factors. Multiplying every matrix entry by an
integer `d` multiplies the Pfaffian at size `2*n` by `d^n`.
Scaling the individual trailing vectors multiplies its value by
the product of their weights. Both theorems use the original pruned
evaluator. For a rational Gram matrix and witness, clearing the two
denominators therefore has an analytic bridge through the corresponding
integer lattice. Transport to rational values, cancellation of the
nonzero common multiplier, and the physical sampler maps are not
yet Lean theorems.


## Independent replay of the extended finite algebra suite (#267)

This intake retains all 19 added source, note and harness blobs at bea6f63d84aca9af0c4e23452247c6111a29a958, with the original research authorship and references recorded in [PR #267](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/267). The eight existing foundation modules match that pinned suite byte for byte. A fresh isolated cloud replay used official Lean 4.19.0, commit 6caaee842e94: **17 modules, 257 checked declarations, zero sorry or custom axioms**. The current verifier keeps its generated objects in a temporary directory.

These are finite and conditional interfaces. In particular, the Clifford/Ginsparg–Wilson variation theorem assumes that CD is skew separately: Ginsparg–Wilson and gamma5-hermiticity do not supply that hypothesis. A separate exact audit tested 6,144 Gaussian-unit monomial fixtures; of 160 satisfying the two latter conditions, only 12 also satisfied Majorana skew, and all 12 satisfied the claimed conditional variation symmetry. The quaternion module checks finite group averages, not continuum Haar estimates. The shooting, Schur, sources and Ward modules take their analytic and physical inputs as assumptions. This does not establish an interacting overlap or Wilson continuum limit, a physical Ward root, or additional score credit.

## The mass gap argument and the chiral ring

These four modules begin the formalization of Kai Xu's mass gap argument
([arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2)) next to our construction. None of them claims a gap.

[`MassGapBootstrap.lean`](MassGapBootstrap.lean) ([note](MassGapBootstrap.md)) proves the low-energy iteration.
Three estimates, given as hypotheses, force a field to vanish between states of low energy, and then
every such state is a multiple of the vacuum. All exponents are natural numbers.

[`ChiralRootDescent.lean`](ChiralRootDescent.lean) ([note](ChiralRootDescent.md)) proves the graded algebra
of the first descendant for any number of sites, and the displacement and simple-root identities for two colors.

[`ChiralMassPolynomial.lean`](ChiralMassPolynomial.lean) ([note](ChiralMassPolynomial.md)) proves that a Pfaffian
with a mass for one chirality is a pure power of this mass, with the exponent fixed by the chirality count.

[`ShellDescent.lean`](ShellDescent.lean) ([note](ShellDescent.md)) proves the algebra of the shell integral around the
chiral field, which decides whether the curl of the supercurrent is a variation.
