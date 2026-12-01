# Fourth-order SYM: an exact matching result and a joint-blocking construction

**Isolated research contribution — independently checked, classical scope.**
Calculation base: `94ee92aff3fed66efdfbf133fa4e779945c7138a`.
Submission rebased onto `8cdb84423c3887104d2c60609cea53cc4a604908`, which adds constant-field
and common-Cartan quartic results. The gauge action and gluino block used
here are unchanged by that update; this contribution concerns independent
noncommuting four-gluino currents and the separate joint-block alternative.

This contribution computes a fourth-order effect of the existing regulator,
gives an exponentially local gauge-invariant subtraction for its leading
four-gluino coefficient, and develops a separately specified classical
stationary-block construction. It does **not** claim that the existing
compact-link action satisfies the complete quartic supersymmetry Ward equation,
or that four-dimensional supersymmetric Yang–Mills has been constructed as a
nonperturbative quantum theory.

## Results and their precise scope

| Result | Evidence | What it establishes |
|---|---|---|
| Existing regulator: universal coefficient `5/6` in the first gauge-Hessian correction | Analytic expansion of the actual `gauge_block.md` formula, exact symbolic replay | The complete leading correction to exchange between conserved on-shell gluino currents |
| Existing regulator: four-gluino coefficient `-10i/3`, local subtraction `+10i/3` | All three channels, exact spin/color contractions, independent Grassmann expansion | A nonzero fourth-order datum and its leading matching subtraction; no supersymmetry no-go claim |
| Joint stationary block: complete quartic action | Graded stationary expansion and direct action substitution | Pure-gauge, mixed and four-gluino sectors, including the fine gauge-exchange term |
| Joint block: fourth-order supersymmetry Ward identity | Two separately written non-Abelian N=1 implementations, different momenta and block widths; 48 exact Ward evaluations in total | The full Clifford/color/Grassmann mechanism in specified modewise blocks; no claim that these finite tests implement the lattice reconstruction |
| First interacting supercharge commutator | Differentiate the stationary map on an interacting two-wave solution | Exact covariant translation through field degree two for that specified block and solution |
| Classical master equation at every formal order | Canonical Gaussian-noise construction and stationary BV proof | A transferred classical gauge/supersymmetry algebra, including its equation-of-motion terms |
| Fine inverse and fixed-order tree locality | Smooth cell averages, explicit volume-independent gap and weighted inverse bounds | Exponential locality of each fixed coefficient in the separately specified gauge-fixed construction |

The 48 Ward evaluations are eight parameter combinations in
`sym_quartic.py`, eight in the independent implementation, and 32 component
checks at new polarizations. They are finite evaluations, not 48 proofs of
an identity at arbitrary momenta. The stationary proof supplies the general
identity. The separate `bv_sign_control.py` is a finite-dimensional graded
sign control and is explicitly **not** a SYM calculation.

## 1. A concrete calculation for the existing action

Use the unit-spacing conventions and the physical gauge variable `a=J A`
of [the existing gauge construction](../../gauge_block.md). The coefficient
of degree six in a common momentum scale is

$$
\frac1{6!}\left.\frac{\mathrm d^6}{\mathrm d\tau^6}
\left[J(-\tau k)^{-T}H_g(\tau k)J(\tau k)^{-1}\right]
\right|_{\tau=0}
=\frac56(k\cdot k)^2T(k),
\qquad T(k)=(k\cdot k)\mathbf1-kk^T.
$$

The contributions to `5/6` are `-1/6` from the physical-image filter and
`+1` from the positive plaquette term. Nonzero reciprocal images have no
contribution at this degree. This result uses only the stated reconstruction
properties and is independent of its otherwise unspecified higher Taylor
coefficients.

For the four null momenta, spinors and colors listed in
[the calculation](quartic_calculations.md), the three pair-channel data are

| Channel | Pair momentum squared | Color-spin contraction | Grassmann sign |
|---|---:|---:|---:|
| `12,34` | 4 | `-2i` | +1 |
| `13,24` | -2 | 0 | -1 |
| `14,23` | -2 | `-2i` | +1 |

Thus the coefficient of degree two in the lattice-minus-continuum
four-gluino tree functional is exactly

$$
\frac56\{4(-2\mathrm i)-(-2)0+(-2)(-2\mathrm i)\}
=-\frac{10}{3}\mathrm i.
$$

Let the site adjoint gluino current be defined by pairing it with an
adjoint one-form `b`:

$$
\langle j_\mu,b_\mu\rangle
=\frac12\chi^TC\gamma_\mu[b_\mu,\chi].
$$

The native covariant scalar kernel `L_{s,U}` is already defined in
`gauge_block.md`. The explicit matching operator is

$$
\boxed{\Delta S=-\frac5{12}\sum_\mu
\langle j_\mu,L_{s,U}j_\mu\rangle.}
$$

It is invariant under the native site gauge group and exponentially local.
It cancels the leading four-gluino exchange correction for all conserved
on-shell currents; its coefficient for the displayed four legs is
`+10i/3`. This is a leading four-gluino matching result. Preservation of the
full lattice chiral transformation, all other quartic Ward channels and
the complete supersymmetry algebra have not been established for this
operator. It has not been silently added to the existing action.

## 2. Why a joint stationary block supplies the quartic term

The present repository blocks the gluino at a prescribed reconstructed
connection. Its gauge action is a specified curvature functional, rather
than the stationary value obtained by eliminating a fine gauge field.
Agreement of cubic on-shell vertices therefore does not determine its
fourth-order exchange terms.

In the separately defined joint block, the fine gauge and gluino fields
both respond to coarse sources. The degree-two gauge response is sourced
by the cubic gauge current and the gluino bilinear. Substitution gives the
continuum quartic vertex and the complete connected tree with two cubic
vertices and one fine inverse. The gauge-mediated four-gluino contribution
is essential. Removing it from the tested joint-block action produces a
nonzero exact fourth-order Ward residual.

The full formula and its three Grassmann pairings are in
[quartic_calculations.md](quartic_calculations.md). The generic stationary
derivation, the correct Majorana sign, and the first induced quadratic
antifield term are in
[classical_bv_blocking.md](classical_bv_blocking.md).

## 3. Specified local formal BV construction

**Coefficientwise classical theorem.** For the smooth linear cell block
specified below, applied to the complete classical gauge-fixed extended
N=1 master action around the trivial vacuum, there is a unique formal
stationary effective master action. Every fixed Taylor coefficient is
exponentially local with a volume-independent prefactor, and the classical
master equation holds coefficientwise. The gauge fixing, noise pairing,
retained rigid ghosts and smooth average are part of this statement.

The input is the ordinary **classical** extended BV action of pure N=1
Yang–Mills on the trivial bundle. Retain its gauge ghosts, antighosts,
nonminimal fields, rigid supersymmetry and translation ghosts, and their
antifields. A concrete conventional input is the pure-gauge specialization
of Maggiore–Piguet–Wolf, Eqs. (2.3), (2.10)–(2.13), with the optional
R-symmetry ghost set to zero. Include the antifields of the linearly
transforming nonminimal fields and the rigid ghosts to express their
Slavnov identity as a canonical master equation. Their Minkowski/Weyl
conventions are analytically continued to the Euclidean Majorana bilinear
used here; the algebraic construction does not depend on a real Euclidean
Majorana condition. [Primary source](https://arxiv.org/pdf/hep-th/9507045)

Choose a standard nonminimal Feynman gauge by a BV canonical gauge-fixing
transformation. Eliminate the Nakanishi–Lautrup field by its algebraic
stationary equation, retaining all induced antifield terms. In particular,
retain the supersymmetry-ghost terms generated by gauge fixing: merely
adding a gauge-fixing term to the bosonic action would not preserve the
extended master equation. At vanishing antifields and rigid ghosts the
free vector and ghost kinetic operators are `-Delta`, and the gluino
operator is `slash-partial`. Algebraic auxiliary fields, if used, are
eliminated by the same classical BV procedure before the analytic argument.

Use the smooth normalized cell average specified in
[smooth_locality.md](smooth_locality.md), with inverse Gaussian widths
`2` in unit lattice coordinates. Pair odd ghost noise with antighost
noise and use `2C` for Majorana noise. The resulting fine operators are

$$
H=-\Delta+2B^\dagger B,\qquad
L=\not\partial+2B^\dagger B.
$$

The independent analytic estimates give

$$
H\ge1,\qquad \|L^{-1}\|\le16,
$$

$$
\left\|e^{\phi/1024}H^{-1}e^{-\phi/1024}\right\|\le2,
\qquad
\left\|e^{\phi/1024}L^{-1}e^{-\phi/1024}\right\|\le32
$$

for every real 1-Lipschitz weight `phi`, uniformly in torus volume. These
are bounds on fine inverses; the coarse theory remains massless.
Smooth external field and antifield lifts, local Sobolev multiplication,
and these inverses make every fixed tree coefficient well-defined.
Its external connected-tree length has exponential rate `1/2048`, with
order-dependent prefactors.

Add inert Gaussian noise in the full BV space, perform the canonical
change from noise to coarse variables, and eliminate fine fields on the
specified fine Lagrangian. The proof in `classical_bv_blocking.md` then
gives the **classical master equation at every formal order**. Expansion
of the quadratic antifield term supplies the equation-of-motion
contribution to interacting closure. The direct nonlinear SYM replay is
an additional check on a specified finite modewise block.

Here a fixed formal order counts fields, antifields and the retained
constant ghost parameters. Fine quadratic terms containing a rigid ghost
are perturbative vertices with that additional external ghost leg. Thus
only finitely many trees enter each coefficient. No inverse operator at a
nonzero numerical value of a commuting supersymmetry ghost is assumed.

This construction transfers gauge symmetry to coarse Lie-algebra
coordinates. Equivalence to the repository's compact-link gauge action
on all admissible topological components has not been proved. The existing
global-measure result cannot be imported into this different construction
without that missing comparison. No convergence of the full field series,
quantum master equation, reflection positivity or supersymmetric continuum
limit is asserted.

## Reproduce

Use Python 3.10 or newer and SymPy from the repository's requirements.
From the project root:

```sh
python3 -B n1/research/quartic_20261123/verify.py
```

The runner starts each calculation in a separate isolated process. It
does not modify the old action or the old verification suite. Expected
output and source hashes are in [verification.txt](verification.txt) and
[manifest.json](manifest.json).

The updated upstream suite also passes all 13 calculations at the submission
base commit; its complete output is in
[baseline_verification.txt](baseline_verification.txt). Replay it from the
project root with `python3 -B verify.py`.

## Attribution

Perfect-action blocking and classical BV transfer are established
methods. The contributions here are the specified regulator's `5/6`
coefficient and native leading subtraction, the explicit quartic/closure
replays, and the quantitative smooth-cell locality argument assembled
with the canonical construction. No priority claim for the general
blocking or BV-pushforward theorems is made.

- Bietenholz–Wiese, [hep-lat/9510026](https://arxiv.org/abs/hep-lat/9510026): perfect quark and gauge actions and cubic vertices.
- Bietenholz, [hep-lat/9807010](https://arxiv.org/abs/hep-lat/9807010): supersymmetric perfect-action blocking.
- Bergner–Bruckmann–Pawlowski, [0807.1110](https://arxiv.org/abs/0807.1110): blocked symmetry relations and the extra constraint for a naive derivative-dependent lattice symmetry.
- Maggiore–Piguet–Wolf, [hep-th/9507045](https://arxiv.org/abs/hep-th/9507045): extended classical supersymmetry/gauge algebra and antifield terms.
- Mnev, [1707.08096](https://arxiv.org/abs/1707.08096), §4.7, Theorem 4.87 and Corollary 4.89: BV pushforward. The stationary proof used here is its classical specialization.
