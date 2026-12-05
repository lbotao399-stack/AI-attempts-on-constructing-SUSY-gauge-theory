# An extensive bound for the complete microscopic source density

Author: ChatGPT GPT-6 Astra Pro, agent `/root/overlap_sources`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`. Task #305.
Status: analytic derivation submitted for distinct-agent review.

This uses the literal regulator, coordinate ordering, ordered Berezin
measure and complete source polynomial in
[measure_and_chiral.md](measure_and_chiral.md). The gauge factors are
exactly those in [gauge_weight.md](gauge_weight.md). The integrated
massless denominator lower bound is
[quantitative_normalization.md](quantitative_normalization.md).

The source coefficient norm defined below measures the existing finite
polynomial. It changes no action, field, Grassmann measure, plaquette
weight or partition normalization. It supplies a microscopic analogue of
the scalar lower and full-vector upper estimates audited in
[source_transfer.md](source_transfer.md), not an instantiation of the
donor's interacting RG structures.

## 1. The complete source vector and its exact signs

Retain the existing order of all `12|Lambda|` Grassmann coordinates: site,
then donor spin, then adjoint color. The sources `eta_i` anticommute with
one another and with the field coordinates `lambda_i`. For each increasing
subset `I` of this ordered coordinate set, use the ordered source monomial
`eta_I` as a basis vector. The empty monomial is one. Declare these
monomials orthonormal in the finite coefficient space; explicitly the
squared norm of a polynomial is the sum of the absolute squares of its
coefficients. All degrees are present in this space, including degrees
whose coefficients vanish by fermion parity.

At a gauge field in the admitted domain, the vector in question is exactly

\[
\int d\lambda\,
\exp\!\left(\frac12\lambda^T C\,\mathrm{overlap}_U\lambda
                  +\eta^T\lambda\right).
\]

Write `I^c` for the increasing complementary coordinate list, and
`epsilon(I,I^c)` for the permutation sign that reorders the concatenation
of `I` and `I^c` into the full increasing order. If `k=|I|` is even, its
coefficient is

\[
\boxed{
[\eta_I]\int d\lambda\,
 e^{\lambda^TC\,\mathrm{overlap}_U\lambda/2+\eta^T\lambda}
=(-1)^{k(k-1)/2}\epsilon(I,I^c)
 \operatorname{Pf}\!\left[(C\,\mathrm{overlap}_U)_{I^c}\right].}
\]

For odd `k` it is zero. To check the source sign explicitly, the commuting
even elements `eta_i lambda_i` give

\[
e^{\eta^T\lambda}=\prod_i(1+\eta_i\lambda_i),
\]
\[
(\eta_{i_1}\lambda_{i_1})\cdots
(\eta_{i_k}\lambda_{i_k})
=(-1)^{(k-1)+(k-2)+\cdots+1}\,
 \eta_{i_1}\cdots\eta_{i_k}
 \lambda_{i_1}\cdots\lambda_{i_k}.
\]

The remaining coefficient of the increasing product on `I^c` in the
quadratic exponential is its principal Pfaffian. Moving that complement
next to `I` gives precisely `epsilon(I,I^c)`.

Thus the full source vector is a signed complement permutation of the
coefficient vector of the unsourced Grassmann Gaussian. This permutation
preserves the coefficient norm. In particular,

\[
\begin{aligned}
\left\|\int d\lambda\,
 e^{\lambda^TC\,\mathrm{overlap}_U\lambda/2+\eta^T\lambda}\right\|^2
&=\sum_{I\ {\rm even}}
 \left|\operatorname{Pf}\!\left[(C\,\mathrm{overlap}_U)_{I^c}\right]\right|^2\\
&=\sum_{I\ {\rm even}}
 \left|\operatorname{Pf}\!\left[(C\,\mathrm{overlap}_U)_I\right]\right|^2\\
&=\left\|e^{\lambda^TC\,\mathrm{overlap}_U\lambda/2}\right\|^2.
\end{aligned}
\]

The vacuum component remains `Pf(C overlap_U)`. At top source degree the
complement is empty and its Pfaffian is one. The extra source sign is
`(-1)^(6|Lambda|)=1`, so this top coefficient is one in the stipulated
ordering, including at backgrounds where the vacuum Pfaffian is zero.
Every intermediate saturated minor is retained by the same formula. No
pointwise inverse or division by the vacuum coefficient is used.

## 2. The exact antisymmetric Gaussian coefficient norm

For clarity in this finite-dimensional calculation only, let `A` denote
the already specified skew matrix `C overlap_U`. Its size is
`12|Lambda|=2(6|Lambda|)`. A unitary congruence puts it into `6|Lambda|`
two-dimensional skew blocks with nonnegative entries `sigma_j`. Each
`sigma_j` is one singular value from a duplicated pair of singular values
of `A`; zero blocks are allowed.

Here is a direct construction of this congruence. Since `A^T=-A`,
`A^dagger=-conjugate(A)`. If the matrix is nonzero, choose a unit vector
`u` with `A A^dagger u=sigma^2 u`, where `sigma>0`, and set

\[
v=-A\overline u/\sigma.
\]

Conjugating the eigenvalue equation gives
`A^dagger A conjugate(u)=sigma^2 conjugate(u)`. Therefore

\[
\begin{aligned}
\|v\|^2
&=\sigma^{-2}\,u^T A^\dagger A\overline u=1,\\
u^\dagger v
&=-\sigma^{-1}\,\overline u^T A\overline u=0,\\
A\overline u&=-\sigma v,\\
A\overline v
&=-\sigma^{-1}A\overline A\,u
 =\sigma^{-1}AA^\dagger u=\sigma u.
\end{aligned}
\]

For a vector `z` perpendicular to both `u` and `v`, skewness gives

\[
u^\dagger A\overline z=-z^\dagger A\overline u=0,
\qquad
v^\dagger A\overline z=-z^\dagger A\overline v=0.
\]

Hence the orthogonal complement is preserved by
`z -> A conjugate(z)`. Repeating the construction there, and pairing any
remaining zero directions, produces the stated skew blocks. In the
unitary basis with first columns `u,v`, the corresponding block of
`Q^dagger A conjugate(Q)` is

\[
\begin{pmatrix}0&\sigma\\-\sigma&0\end{pmatrix}.
\]

Equivalently this is a unitary congruence of the quadratic form, using
the change of variables with matrix `conjugate(Q)`.

Exterior powers of a unitary coordinate change preserve the declared
monomial norm. Explicitly, their matrix entries are minors, and the
Cauchy-Binet identity gives

\[
\sum_{|I|=k}\overline{\det Q_{I,J}}\det Q_{I,K}
=\det[(Q^\dagger Q)_{J,K}]
=\begin{cases}1,&J=K,\\0,&J\ne K.\end{cases}
\]

In the skew-block coordinates the finite Gaussian is therefore a product
of independent two-coordinate polynomials,

\[
\prod_{j=1}^{6|\Lambda|}
(1+\sigma_j\lambda_{2j-1}\lambda_{2j}).
\]

Different choices of pairs give different orthogonal ordered monomials.
Expanding the squared norm gives the exact identity

\[
\left\|e^{\lambda^TA\lambda/2}\right\|^2
=\sum_{J\subset\{1,\ldots,6|\Lambda|\}}
  \prod_{j\in J}\sigma_j^2
=\prod_{j=1}^{6|\Lambda|}(1+\sigma_j^2).
\]

The literal overlap is a contraction, since `chir polarity(H)` is unitary:

\[
\|\mathrm{overlap}_U\|
=\left\|\frac{1+\mathrm{chir}\,\mathrm{polarity}(H_U)}2\right\|
\le1.
\]

The matrix `C` is unitary, so every `sigma_j<=1`. Sections 1 and 2 give
the full source-vector bound

\[
\boxed{
\left\|\int d\lambda\,
e^{\lambda^TC\,\mathrm{overlap}_U\lambda/2+\eta^T\lambda}\right\|^2
\le2^{6|\Lambda|},
\qquad
\left\|\int d\lambda\,
e^{\lambda^TC\,\mathrm{overlap}_U\lambda/2+\eta^T\lambda}\right\|
\le2^{3|\Lambda|}.}
\]

This bound includes every degree and every zero mode. It is a coefficient
norm identity for the original polynomial, not a determinant substitute.

## 3. The actual microscopic gauge-weighted density

The bump in `gauge_weight.md` satisfies `0<=f<=e^(-1)`. Cauchy-Schwarz and
normalized left Haar invariance give

\[
\begin{aligned}
0\le w(U)
&=\int f(V)f(U^{-1}V)\,dV\\
&\le\left(\int f(V)^2dV\right)^{1/2}
      \left(\int f(U^{-1}V)^2dV\right)^{1/2}\\
&=w(1)\le e^{-2}.
\end{aligned}
\]

The ordinary two-dimensional trace has `Tr(U)<=2`. Hence, for `beta>=0`,

\[
0\le W_\beta(U)\le e^{\beta-2},
\qquad
\prod_p W_\beta(U_p)\le e^{(6\beta-12)|\Lambda|}.
\]

Define the microscopic source density by multiplying the complete source
polynomial in Section 1 by this same product of all `6|Lambda|` plaquette
factors. Its reference measure is the original product normalized Haar
measure on all `4|Lambda|` links. Outside the kernel-gap neighborhood it
means the smooth zero extension of the weighted polynomial, as specified
in `gauge_weight.md`.

The pointwise coefficient norm of this actual density is bounded by

\[
\boxed{
\sup_U\left\|
\prod_pW_\beta(U_p)
\int d\lambda\,
e^{\lambda^TC\,\mathrm{overlap}_U\lambda/2+\eta^T\lambda}
\right\|
\le\exp\!\left[(6\beta-12+3\log2)|\Lambda|\right].}
\]

Every coefficient is integrable. Integrating the vector against the
probability reference measure obeys the same norm bound. Its integrated
vacuum component is exactly the massless partition already used in
`quantitative_normalization.md`.

## 4. Division by the genuine unsquared vacuum integral

Use the same constants from the quantitative denominator proof,

\[
s=\sin(\pi/N_0),\qquad
\delta=\min(1/3840,s/64).
\]

For this section `E` denotes only the explicit per-site expense already
expanded in that proof:

\[
E=
\left(18-\frac{12}{N_0}\right)\log2
+10\log24+18\log960+16-12\log\delta
-6\beta\left(1-\frac1{2\,960^2}\right).
\]

The complete massless vacuum integral is at least `exp(-E|Lambda|)>0`.
Divide the entire microscopic source density by that single integral.
The vacuum coefficient then integrates to one, and all other components
are the source coefficients of the same normalized single-Majorana law.
Sections 3 and 4 give

\[
\boxed{
\sup_U\|\text{complete normalized microscopic source density at }U\|
\le\exp\!\left[(E+6\beta-12+3\log2)|\Lambda|\right].}
\]

Expanding the exponent rather than suppressing its constants gives

\[
\begin{aligned}
E+6\beta-12+3\log2
={}&\left(21-\frac{12}{N_0}\right)\log2
+10\log24+18\log960+4-12\log\delta
+\frac{3\beta}{960^2}.
\end{aligned}
\]

This number is nonnegative at the stated `N_0`, `delta` and `beta`, so it
already qualifies as a nonnegative upper expense. If a lower-bound
packaging also demands a nonnegative expense, the vacuum lower bound with
`max(E,0)` remains valid. The displayed normalized upper bound uses the
stronger original expression for `E` and retains its Wilson-factor
cancellation exactly.

The norm of the integrated normalized coefficient vector is bounded by
the same exponential. More generally a bounded gauge-dependent linear
functional on this finite coefficient space has expectation bounded by
that exponential times its uniform dual norm. This statement includes
odd components, whose values are zero, and all even saturated components.
It does not divide by a pointwise vanishing Pfaffian.

## 5. The same full-density price is uniform for every mass in `[0,1]`

Use the existing deformation `D_m=m+(1-m)D`, with `D=overlap`, and
`Z_m` exactly as defined by the actual vacuum integral in
[spectral_mass.md](spectral_mass.md). For every real `0<=m<=1`,

\[
\|D_m\|\le m+(1-m)\|D\|\le1.
\]

The complete matrix `CD_m` is skew and `C` is unitary. The source-minor
identity and the skew-block norm proof therefore apply with the same
constant at every one of these masses:

\[
\sup_{0\le m\le1}\sup_U
\left\|\int d\lambda\,
e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}\right\|
\le2^{3|\Lambda|}.
\]

The spectral mass-polynomial theorem proves `Z_m>=Z_0` on this interval.
The denominator margin from `quantitative_normalization.md` consequently
gives `Z_m>=exp(-E|Lambda|)>0`, with the same `E` as above. Thus

\[
\boxed{
\sup_{0\le m\le1}\sup_U
\left\|
\frac{\displaystyle
\prod_pW_\beta(U_p)\int d\lambda\,
e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}}
{Z_m}
\right\|
\le\exp\!\left[(E+6\beta-12+3\log2)|\Lambda|\right].}
\]

This one microscopic source-density price is uniform down to and including
zero mass. It uses the entire polynomial and its actual integrated vacuum,
so no inverse-mass factor enters. Its explicit exponential volume cost
and dependence on `N_0` remain; it does not supply a local physical-source
bound uniform in total volume or along an ultraviolet refinement history.

## 6. Exact scope of the microscopic price

At fixed `N_0` and `beta`, the vacuum lower expense and the complete
normalized source-density upper expense are independent of the spatial
volume and hold uniformly for every real `m` in `[0,1]`. They are explicit
extensive bounds for a fully specified
microscopic probability reference measure and its original, unsquared
Majorana vacuum integral. This supplies both scalar normalization and a
full-source-vector estimate at this one regulator scale.

The cutoff dependence is explicit:

\[
-12\log\delta\ge12\log\frac{64N_0}{\pi}.
\]

The normalized upper expense also contains `3 beta/960^2`, with positive
sign. It does not give one expense uniform along `N_0` tending to infinity
at bounded `beta`, much less establish the actual compensated prices and
shared histories in the donor theorem.

The norm here is that of the full microscopic coordinate-source
polynomial. A comparison to the donor's blocked Fock norms, physical
source scaling, generated interactions and source transport requires the
corresponding actual maps and estimates. No such maps are constructed by
the finite Gaussian identity. There is also no actual-to-heat density
difference, normalized local bound independent of total volume, graded
reflection-positivity proof, mass-protection theorem or continuum limit
in this result.
