# Magnetic multiplicity prevents a uniform four-holonomy fractional moment

5 December 2026 (Asia/Shanghai). Issue #305, `adjoint_overlap`, C14
method boundary. Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro,
`/root/overlap`. Scientific input:
`35deed1870084fb8284d09dd254b9b13c4f57685`.

The power `6/5` in the reviewed
[neutral-resonance theorem](neutral_resonance_fractional_source_moment.md)
cannot be extended uniformly to every four-holonomy fiber. The original
model has an explicit index-zero magnetic fiber with a divergent such
conditional moment. Its full physical terminal source detects every
zero mode. Fatou's lemma then excludes a uniform conditional constant
on any transverse neighborhood of this fiber, including an essential
uniform constant. This is **not** a divergence theorem for the integral
over all gauge coordinates. Transverse fluctuations remain in that
integral and may restore integrability.

## 1. Original fields with three magnetic flux units

Keep `N=32b`, `b=3^j`, the original thermal spin seam, `D`, `C`,
`Q_b`, `c_b=(1-b^{-1})/2`, and `r=12*32^4`. The original nonnegative
vacuum and physical terminal top densities are

\[
p=\operatorname{Pf}(CD),\qquad
T_b=c_b^{r/2}\operatorname{Pf}\!\left(
C\left[D+(bc_b)^{-1}Q_b^\dagger Q_b\right]\right).
\tag{1}
\]

Every row of `Q_b`, every spinor coordinate, and every original color
is retained. The full matrix `Q_b^dagger Q_b` in (1) is the existing
physical kernel, with its original normalization.

Use the periodic magnetic links of
[the magnetic multiplicity proof](magnetic_flux_multiplicity_review.md),
with three units instead of one. Thus `phi=6 pi/N^2`,
`sigma_3=diag(1,-1)`, and for the first two integer coordinates `s,t`,

\[
\begin{aligned}
U_2(s,t)&=e^{i\phi s\sigma_3},\\
U_1(N-1,t)&=e^{-6\pi i t\sigma_3/N},\\
U_1(s,t)&=1\quad(s<N-1).
\end{aligned}
\tag{2}
\]

These links are independent of coordinates three and four. Multiply
every direction-one and direction-two link by the respective commuting
flat factors `exp(i alpha_1 sigma_3/N)` and
`exp(i alpha_2 sigma_3/N)`, and set

\[
U_3=e^{i\alpha_3\sigma_3/N},\qquad
U_4=e^{i(\pi/2+\alpha_4)\sigma_3/N},
\qquad |\alpha_\mu|\le1/16.
\tag{3}
\]

The oriented fundamental plaquette is `exp(i phi sigma_3)` on
every 12 face, including both seams, and is identity in every other
plane. The largest adjoint plaquette chord therefore obeys

\[
e=2\sin(6\pi/N^2)\le12\pi/N^2.
\tag{4}
\]

For all sufficiently large members of the sequence the links lie
strictly inside the positive region of the original gauge weight.
The donor Wilson kernel has squared gap at least
`1-360 pi/N^2`, hence at least `1/2`. These facts hold for the
whole holonomy box, since the flat factors change no plaquette.

The original Wilson deficit is exactly

\[
E=N^4[1-\cos(6\pi/N^2)],\qquad
0<\beta E\le18\pi^2\beta.
\tag{5}
\]

In particular the complete original gauge factor is strictly positive
and constant in these four holonomies. It cannot suppress a singularity
within this conditional fiber. No action-only statement about the
probability of a full transverse neighborhood is inferred from (5).

## 2. At least 24 exact zero modes, with full four-dimensional index zero

The two charged adjoint lines of (2) have charges `2,-2`. Their
smooth two-dimensional Dirac indices have absolute value six.
The imported primary theorem is Aoki, Fukaya, Furuta, Matsuo, Onogi
and Yamaguchi, [The index of lattice Dirac operators and K-theory,
Definition 3.3 and Theorem 3.8](https://link.springer.com/article/10.1007/s11005-026-02080-w).
It applies to a fixed smooth Hermitian bundle on a flat torus, in
particular dimension two, at fixed physical Wilson mass and sufficiently
fine sampling. The explicit
[mass homotopy](smooth_index_bridge.md) transfers that result to the
literal dimensionless donor mass one. For the present field its lower
gap along `M/N<=s<=1` is

\[
\sqrt{1-360\pi/N^2}-(1-s)
\ge s-360\pi/N^2>0
\tag{6}
\]

once `N` is sufficiently large at fixed `M>0`. The refinement
threshold of the external theorem is existential; no numerical
threshold is claimed for that theorem. Turning on `alpha_1,alpha_2`
then preserves each two-dimensional index by the mass-one gap (4).

At `alpha_3=alpha_4=0`, the charged adjoint time momenta include
zero: the `+2` line has the original thermal momentum `-pi/N`
shifted by `+pi/N`, and the `-2` line has `+pi/N` shifted by
`-pi/N`. Each also has spatial-three momentum zero. On these
actual Fourier fibers the spectator Wilson differences vanish.
The full four-spin Wilson matrix is two copies of the original
two-spin magnetic Wilson matrix. Polar functional calculus preserves
this direct-sum identity, so the same statement holds for the full
overlap matrix. Both copies and both charged lines are counted:

\[
\dim\ker D\ge 2\cdot2\cdot6=24.
\tag{7}
\]

This is a multiplicity argument inside the full matrix. No mode,
representation, color line, or source is removed from the regulator.
The neutral color and every other Fourier fiber remain in (1).

For `alpha_4` nonzero in the box (3), every charged time momentum
has sine of magnitude at least `sin(2|alpha_4|/N)>0`; the neutral
color has its original thermal gap. The full static Fourier identity
in the magnetic supplier applies separately to these exact invariant
fibers. Using the conservative full Wilson norm bound 13 gives

\[
\sigma_{\min}(D)\ge
\frac{\sin(2|\alpha_4|/N)}{26}>0.
\tag{8}
\]

The four-dimensional index is zero there. Its defining gapped Wilson
sign is continuous throughout (3), so the full index remains zero
also at `alpha_3=alpha_4=0`. The zero modes in (7) thus occur in
opposite four-dimensional chiralities. This is a neutral resonance,
not a vacuum-null open charged component.

## 3. The original physical average detects every zero mode

The all-collar zero-mode stiffness estimate in
[fixed_resolution_saturation.md](fixed_resolution_saturation.md) is

\[
\|\nabla_Uv\|\le\sqrt{60e}\,\|v\|
\qquad(v\in\ker D).
\tag{9}
\]

Its proof uses the full Wilson polar identity and its mass-one gap;
it requires no continuum approximation of an eigenvector.

Transport the values in each physical cell to its root by the
increasing-coordinate axial path, only to compare their averages.
Because every face outside plane 12 is exactly flat, only one of
the four internal coordinate differences changes in these frames.
Its link discrepancy is at most `(b-1)e`: at most `b-1` swaps
between directions one and two are needed. The norm of the complete
internal difference array in these frames is therefore at most

\[
\|\nabla_Uv\|+(b-1)e\|v\|.
\tag{10}
\]

The free Neumann gap on a side-`b` cell is
`4 sin^2(pi/(2b))>=4/b^2`. Consequently the distance of the
transported values from their ordinary cell means is bounded by
`b/2` times (10). The norm of those means, reconstructed as
constant values in their cells, is exactly the norm of the normalized
axial averages with weights `b^{-2}`.

Compare these averages with the actual hierarchical averages `Q_b`.
Both root paths are monotone. Only inversions of directions one
and two cost anything, and their number is at most `(b-1)^2`
per path. Cauchy--Schwarz over each full cell and the disjoint
supports of different cells give an averaging-map difference at
most `(b-1)^2e`. The triangle inequality for the cell means and
their deviations, without introducing another field operator, gives

\[
\begin{aligned}
\|Q_bv\|
&\ge\left[1-\frac b2\sqrt{60e}-\frac32b^2e\right]\|v\|\\
&\ge\left[1-\frac{\sqrt{720\pi}}{64}
                 -\frac{18\pi}{1024}\right]\|v\|\\
&>\left[1-\frac{54}{64}-\frac9{128}\right]\|v\|
=\frac{11}{128}\|v\|.
\end{aligned}
\tag{11}
\]

Here `pi<4` and `720*4=2880<54^2=2916` justify the strict
rational estimate. This applies to every exact zero mode, even
if the kernel is larger than the lower bound (7).

For the exact matrix in (1), taking the real part of a null-vector
quadratic form gives

\[
\|Dv\|^2+(bc_b)^{-1}\|Q_bv\|^2=0.
\]

Equation (11) therefore makes that full matrix invertible at every
resonance in (7). Its original Pfaffian is nonnegative by accretive
continuation and is thus strictly positive. Hence `T_b>0` there.
Continuity and compactness in `alpha_1,alpha_2` give a strictly
positive lower bound for `T_b` on a sufficiently small common
neighborhood of the resonance surface. This bound may depend on
the fixed cutoff; no uniform lower probability is claimed.

## 4. Divergence in the actual four-holonomy fiber

Compare a field at `alpha_3,alpha_4` to the field with the same
`alpha_1,alpha_2` and `alpha_3=alpha_4=0`. Changing the two
charged Fourier phases changes the full Wilson matrix by at most
`2(|alpha_3|+|alpha_4|)/N`. The half-sign resolvent estimate at
gap `1/sqrt(2)` therefore gives

\[
\|D(\alpha)-D(\alpha_1,\alpha_2,0,0)\|
\le\frac2N\sqrt{\alpha_3^2+\alpha_4^2}.
\tag{12}
\]

At least 24 full singular values have this upper bound by (7).
Every remaining singular value is at most one, by the exact overlap
normalization. Since the physical Pfaffian is the square root of
the absolute determinant, the complete matrix consequently obeys

\[
0\le p(\alpha)
\le\left(\frac2N\right)^{12}
      (\alpha_3^2+\alpha_4^2)^6.
\tag{13}
\]

Use genuine local coordinates on the original product of link groups.
At one marked link in each direction let the corresponding `alpha`
replace its Cartan coordinate, and keep its two other coordinates.
All three coordinates at every unmarked link remain independent
transverse coordinates `y`. Multiplying the central links (2)--(3)
by those local group coordinates has invertible differential at
`y=0`; the four marked Cartan derivatives have magnitude `1/N`.
For sufficiently small transverse coordinates this gives a full
coordinate chart with positive smooth Haar Jacobian. The original
plaquette product also stays strictly positive. Thus the conditional
gauge density `d mu_beta(alpha|y)` on a fixed smaller holonomy box
is the original density, with a positive continuous Jacobian. The
box is chosen inside the common positive-`T_b` neighborhood of
Section 3, and a further transverse reduction preserves that positivity.
The chart complement remains part of the original full gauge integral.

At `y=0`, equations (11)--(13) make the numerator of the conditional
moment divergent:

\[
\int p\left(\frac{T_b}{p}\right)^{6/5}
                  d\mu_\beta(\alpha\mid0)
=\int T_b^{6/5}p^{-1/5}\,d\mu_\beta(\alpha\mid0)
=+\infty.
\tag{14}
\]

Indeed on a fixed sub-box of `alpha_1,alpha_2` its integrand has
a positive lower multiple of
`(alpha_3^2+alpha_4^2)^(-6/5)`. The two transverse holonomy
coordinates therefore have radial integral

\[
\int_0^{1/32}u^{1-12/5}\,du
=\int_0^{1/32}u^{-7/5}\,du=+\infty,
\tag{15}
\]

where a smaller fixed positive upper endpoint is used if needed.
Equation (8) makes the conditional vacuum denominator strictly
positive; compactness makes it finite. Thus the normalized
conditional power-`6/5` moment is infinite. This conclusion holds
for every finite `beta>=0` at each sufficiently fine cutoff.

## 5. Failure of an essential uniform constant nearby

Keep the coordinate box in Section 4 fixed at one such cutoff.
The complete coefficients `p` and `T_b`, the original gauge
weight, and the Haar Jacobian are continuous in `alpha,y`.
On the resonance surface `T_b` has the strictly positive lower
bound just proved. The extended nonnegative integrand
`T_b^(6/5)p^(-1/5)`, with value infinity where `p=0<T_b`, is
lower semicontinuous there; it is continuous where `p>0`.
Fatou's lemma along every sequence of transverse data tending to
zero and (14) give a lower limit of infinity for its fiber integral.
Meanwhile the conditional vacuum denominator converges to its
strictly positive finite value at zero.

It follows that for every finite proposed bound, an entire
sufficiently small transverse neighborhood violates that bound.
These neighborhoods have positive measure in the full coordinate
chart. Hence an essential uniform conditional bound cannot be
rescued by excluding the single exactly Abelian fiber.

This rules out extending the neutral theorem by a uniform
four-holonomy power-`6/5` estimate on all original fields.
It does not rule out averaging the divergent conditional constants
over the remaining coordinates, a different set of varying gauge
coordinates, or a weaker full-measure integrability mechanism.
No bound or divergence for the original unrestricted ratio
`integral T_b/Z_0` follows. C14, B08.5, and both route scores
are unchanged.

## 6. Source pins and finite replay

All following source blobs belong to the scientific input commit
stated above:

| Source | Git blob |
|---|---|
| `magnetic_flux_multiplicity_review.md` | `50757f993975a83b190b1aa34e610f2d00274687` |
| `fixed_resolution_saturation.md` | `cc8b2e0e26c2a30a0c4daee11a8abca7ce5aaf52` |
| `smooth_index_bridge.md` | `c8f58df9632f992f9c1404a3302be2ca14ce7ca6` |
| `gauge_weight.md` | `b48862a87ad76d1e70707bb647f582671a73238f` |
| `spectral_mass.md` | `a810a09999f758d7e4cd4db668409fff03e6bf27` |
| `uv20_exact_blocking.md` | `f1c9be16f985bef85869c7c86f04981537aa3ca4` |
| `verify_overlap.py` | `a44feca2f350f0c68c8db0ff474cb7cbf8d9804b` |

The author directly read the external primary theorem's Definition
3.3 and Theorem 3.8. The adjacent
[`check_magnetic_holonomy_fractional.py`](check_magnetic_holonomy_fractional.py)
passed **66 exact assertions**. It verifies exact
flux words, physical charge counting, the complete spin multiplicity,
the rational detection budget, and the integrability exponent.
It does not establish the imported index theorem, perform a
physical gauge quadrature, or certify the Fatou argument.

Signed: ChatGPT GPT-6 Astra Pro, `/root/overlap`.
