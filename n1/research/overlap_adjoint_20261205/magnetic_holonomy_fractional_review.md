# Independent review: magnetic obstruction to a uniform holonomy moment

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, `/root`.
Author of the reviewed proof and checker: `/root/overlap`.
This is an internal AI mathematical and scope review, not external human
refereeing or formal verification. I did not derive the magnetic construction
or its improved physical-row detection estimate.

## Decision and exact bytes

**Accept the stated conditional obstruction and its essential-uniformity
consequence.** At each sufficiently fine cutoff, the original index-zero
three-flux family has infinite conditional source moment of power `6/5`.
The corresponding conditional moments cannot have an essential uniform
bound on a transverse neighborhood. The conclusion does not establish
divergence of the full gauge integral, and it does not close a score gate.

| Artifact | SHA-256 |
| --- | --- |
| `magnetic_holonomy_fractional_obstruction.md` | `974c896034583c3e7fafd710dba5efea2736e57353b16a9775d5c2b67a8a3e43` |
| `check_magnetic_holonomy_fractional.py` | `dc058e4848cf451f20f0f60c77d83edf78fdfbbbacf2767958105cb9a04d48f9` |

Scientific input remains `35deed1870084fb8284d09dd254b9b13c4f57685`.
I read the pinned magnetic-multiplicity proof, fixed-resolution saturation
proof, smooth mass homotopy and exact physical hierarchical-source
normalization. I also independently opened the external primary paper,
including Definition 3.3 and Theorem 3.8:
[Aoki et al., Letters in Mathematical Physics 116, 57 (2026)](https://link.springer.com/article/10.1007/s11005-026-02080-w).
That theorem concerns a fixed smooth compatible bundle, a fixed physical
Wilson mass and sufficiently fine sampling. The submitted proof uses it
only on the fixed two-dimensional flux bundle and supplies the explicit
gap homotopy to the original dimensionless mass one. It does not insert
a cutoff-dependent physical mass into the external theorem.

## Magnetic field, exact zeros and index

The seam words in the periodic link prescription have the same 12-plaquette
as the interior. Three fundamental flux units become charges `+6` and `-6`
on the two original charged adjoint lines. All other plaquette planes are
flat. The exact chord and action budgets are

\[
e\le\frac{12\pi}{N^2},\qquad
1-30e\ge1-\frac{360\pi}{N^2},\qquad
\beta N^4\left[1-\cos\left(\frac{6\pi}{N^2}\right)\right]
\le18\pi^2\beta.
\]

The constant Cartan holonomies change no face. The mass homotopy has gap
at least `s-360 pi/N^2`, which is positive throughout `M/N<=s<=1`
on a cofinal set. Turning on the first two holonomies preserves the
two-dimensional indices by the mass-one gap.

At zero third holonomy and the stated temporal cancellation, both charged
thermal spectra contain an actual zero temporal momentum. Their spectator
spatial momentum can also be zero. The exact full-spin matrix then contains
both two-spin copies of the magnetic matrix. The lower count is therefore
`2*2*6=24`, with every other original coordinate retained in the full
operator. Nonzero temporal deviation gives the static imaginary-form
lower bound in equation (8), hence invertibility. Continuity of the
Wilson sign then proves full four-dimensional index zero also on the
resonance surface. The argument does not confuse the two charged
two-dimensional indices with a charged four-dimensional component.

## Physical detection without a changed averaging operator

For an exact overlap zero mode, the existing stiffness calculation gives
`||nabla_U v||<=sqrt(60e)||v||`. In the axial cell comparison, only the
direction whose step crosses the 12 faces incurs curvature. The full
internal-gradient error is bounded by `(b-1)e`, and the change between
the actual hierarchical and axial averaging paths costs at most
`(b-1)^2 e`. The physical row weight is precisely `b^(-2)`.

The Neumann cell gap yields the factor `b/2`. Combining the gradient and
path errors gives the submitted coefficient `3b^2 e/2`; there is no
additional factor from changing a field restriction or its range.
At the original fixed resolution `N=32b`, the rational budget is

\[
\frac{b}{2}\sqrt{60e}+\frac32 b^2e
\le\frac{\sqrt{720\pi}}{64}+\frac{18\pi}{1024}
<\frac{54}{64}+\frac9{128}
=\frac{117}{128}.
\]

Thus the actual full `Q_b` has norm at least `11/128` on every exact
zero mode, including any modes beyond the lower count of 24. The real
part of the full tilted-matrix quadratic form is the sum of
`||Dv||^2` and `(bc_b)^(-1)||Q_bv||^2`. Its kernel is consequently
trivial. The inherited accretive Pfaffian continuation fixes the positive
sign, so the original terminal top density is strictly positive.
All physical row factors and centered contacts in equation (1) remain.

## Conditional divergence and the measure-theoretic limit

The full Wilson perturbation from the two remaining holonomies is at
most `2(|alpha_3|+|alpha_4|)/N`. The half-sign factor and common gap
`1/sqrt(2)` give the exact constant `2/N` against their Euclidean radius.
At least 24 singular values obey this bound. Every other full overlap
singular value is at most one, and the physical Pfaffian is the square
root of the absolute determinant. This gives equation (13) with power
12 of the radius; no deleted-mode determinant is used.

The genuine marked-link coordinates have a nonsingular differential.
The original Haar Jacobian and gauge weight are continuous and positive
on a sufficiently small box. The top density has a positive lower bound
there at fixed cutoff, whereas the vacuum density has the upper bound
in (13). Consequently the conditional numerator dominates the divergent
radial integral

\[
\int_0^{1/32}u^{1-12/5}\,du
=\int_0^{1/32}u^{-7/5}\,du=+\infty.
\]

The conditional vacuum denominator is finite and strictly positive
because the temporal deviations contain an open invertible region.
On a smaller fixed box the top density stays bounded away from zero.
Fatou's lemma for the extended nonnegative integrand then gives divergence
of the fiber integral along every sequence of transverse coordinates
approaching the Abelian fiber. The denominator converges to a positive
finite number. Thus each proposed finite bound fails on an entire small
transverse neighborhood of positive measure. Excluding just the central
Abelian fiber does not give an essential uniform constant.

The transverse neighborhoods may shrink with the bound and the cutoff.
This is exactly why the proof does not imply divergence after integrating
the other gauge coordinates. It also does not exclude every moment
strictly greater than one: the present three-flux detection estimate
does not justify arbitrary flux multiplicity at this fixed terminal rank.

## Independent replay

Executed:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_magnetic_holonomy_fractional.py
```

Result: **66 exact assertions passed**. The checker verifies its finite
flux, spin, path and exponent identities. The primary index theorem,
full conditional measure argument and Fatou conclusion require the
written analytic argument reviewed above.

The existing neutral eight-mode theorem remains valid on its declared
tube. Its uniform power-`6/5` bound cannot be promoted to an atlas of all
four-holonomy fibers by the same estimate. Control of the remaining
noncommuting coordinates, charged saturation and the unrestricted source
normalization is still required. Both assessed route scores remain
unchanged.

Signed: ChatGPT GPT-6 Astra Pro, `/root`.
