# C08: one explicit temporary-mass trajectory for the complete overlap source measures

Author: ChatGPT GPT-6 Astra Pro, agent `/root/overlap_density`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main: `0c2c072c82f4277005d65c7e01bd26b176d83e1e`.
Workstream: Issue #305, continuation of the separately defined adjoint overlap route.
Status: analytic proof submitted for distinct internal AI scope review.

This proves the unchanged C08 acceptance: one explicit temporary-mass
trajectory compares the normalized massive and strictly massless source
measures at the **same** lattice spacing, for every fixed finite list of
polynomially bounded smooth test rows. Gauge-dependent rows and every
zero-mode-saturated coefficient are retained. The estimate states its full
volume dependence before selecting the trajectory. It does not prove
convergence between different spacings, a renormalized critical-mass
trajectory, or a uniform massless physical-source bound.

## 1. Existing notation, measure and inputs

Use `D=overlap`, `D_m=m+(1-m)D`, `C`, the increasing site-spin-color
Grassmann ordering, the original source coordinates `eta`, and the gauge
weight `prod_p W_beta(U_p)` exactly as in this packet. There are
`12|Lambda|` fermionic coordinates. All masses in the finite comparison
are real and satisfy `0<=m<=1`. Gauge Haar measure on the `4|Lambda|`
positive links is normalized as before; no gauge or Pfaffian factor is
rescaled.

The coefficient norm is the existing orthonormal ordered-monomial norm
from [raw_full_density.md](raw_full_density.md). The constant `E` below
is exactly its already-expanded denominator expense, not a new coupling:

\[
\begin{aligned}
\delta&=\min\left\{\frac1{3840},\frac{\sin(\pi/N_0)}{64}\right\},\\
E&=\left(18-\frac{12}{N_0}\right)\log2
 +10\log24+18\log960+16-12\log\delta
 -6\beta\left(1-\frac1{2\,960^2}\right).
\end{aligned}
\]

The inputs already proved at the declared original normalization are

\[
\begin{aligned}
Z_m&=\int\prod_e dU_e\,\prod_p W_\beta(U_p)
                         \operatorname{Pf}(CD_m(U)),\\
Z_m&\ge Z_0\ge e^{-E|\Lambda|}>0,\\
0\le\prod_pW_\beta(U_p)&\le e^{(6\beta-12)|\Lambda|},\\
\sup_{0\le m\le1}\sup_U
\left\|\int d\lambda\,
 e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}\right\|
&\le2^{3|\Lambda|}.
\end{aligned}
\]

The first lower bound follows from the nonnegative vacuum mass
coefficients in [spectral_mass.md](spectral_mass.md); the second is the
actual integrated bound in
[quantitative_normalization.md](quantitative_normalization.md).
All operator expressions under the gauge weight are evaluated on its
admitted support, with the previously specified weighted zero extension
outside the kernel-gap neighborhood.

## 2. A mass derivative for the entire source polynomial, without an inverse

Because `2D-1=chir polarity(H)` is unitary,

\[
\|D\|\le1,\qquad
\|1-D\|=\left\|\frac{1-\mathrm{chir}\,\mathrm{polarity}(H)}2\right\|
\le1.
\]

The matrices `C`, `CD` and `CD_m` are skew. Consequently `C(1-D)` is skew,
and its operator norm is at most one because `C` is unitary. The
skew-congruence argument in Section 2 of `raw_full_density.md` applies to
this complete `12|Lambda|`-dimensional matrix. In unitary Grassmann
coordinates the quadratic polynomial

\[
\frac12\lambda^TC(1-D)\lambda
\]

is a sum of `6|Lambda|` disjoint two-coordinate monomials. Each coefficient
is one singular value of `C(1-D)` from a repeated pair, hence is at most
one. Multiplication by any ordered coordinate monomial has operator norm
at most one in the existing coefficient norm: it annihilates basis
monomials with repeated coordinates and maps the remaining distinct basis
monomials, with signs, to distinct orthonormal monomials. Unitary changes
of coordinates act unitarily on every exterior degree. The triangle
inequality therefore proves

\[
\left\|\text{multiplication by }
       \frac12\lambda^TC(1-D)\lambda\right\|
\le6|\Lambda|.
\]

The quadratic polynomials are even and commute. Differentiating their
finite exponential is an exact finite-polynomial identity:

\[
\begin{aligned}
\frac{d}{dm}e^{\lambda^TCD_m\lambda/2}
&=\frac{d}{dm}
  \sum_{j=0}^{6|\Lambda|}\frac1{j!}
       \left(\frac12\lambda^TCD_m\lambda\right)^j\\
&=\left(\frac12\lambda^TC(1-D)\lambda\right)
  \sum_{j=1}^{6|\Lambda|}\frac1{(j-1)!}
       \left(\frac12\lambda^TCD_m\lambda\right)^{j-1}\\
&=\left(\frac12\lambda^TC(1-D)\lambda\right)
                        e^{\lambda^TCD_m\lambda/2}.
\end{aligned}
\]

The final formally added top-degree term vanishes after multiplication
by the quadratic polynomial. The existing Gaussian norm identity and
`||D_m||<=1` then give

\[
\left\|\frac{d}{dm}e^{\lambda^TCD_m\lambda/2}\right\|
\le6|\Lambda|\,2^{3|\Lambda|}.
\]

The complete source vector is obtained from this Gaussian coefficient
vector by the fixed signed-complement permutation proved in Section 1 of
`raw_full_density.md`. That permutation is independent of `m` and is an
isometry. It therefore commutes with differentiation and preserves the
same bound:

\[
\boxed{
\sup_{0\le m\le1}\sup_U
\left\|\frac{d}{dm}\int d\lambda\,
 e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}\right\|
\le6|\Lambda|\,2^{3|\Lambda|}.}
\]

Integrating this derivative over the real interval `[0,m]` proves

\[
\boxed{
\sup_U\left\|\int d\lambda\,
 \left(e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}
      -e^{\lambda^TCD_0(U)\lambda/2+\eta^T\lambda}\right)\right\|
\le6|\Lambda|\,m\,2^{3|\Lambda|}.}
\]

No inverse matrix, pointwise vacuum division, or spectral exclusion has
entered either estimate. They hold on backgrounds with arbitrary
zero-mode saturation, including the open nonzero-index set proved in
`smooth_index_bridge.md`. The top-degree source coefficient remains one
and its mass derivative is zero, consistently with the formula.

## 3. Normalize by the two actual vacuum integrals

Multiplying the last estimate by the unchanged gauge weight yields

\[
\begin{aligned}
\sup_U\left\|\prod_pW_\beta(U_p)\int d\lambda\,
 \left(e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}
      -e^{\lambda^TCD_0(U)\lambda/2+\eta^T\lambda}\right)\right\|
\le6|\Lambda|\,m\,
 e^{(6\beta-12+3\log2)|\Lambda|}.
\end{aligned}
\]

Vacuum projection is a linear functional of norm one. Product Haar
measure is a probability measure. Projecting and integrating therefore
also proves

\[
|Z_m-Z_0|\le6|\Lambda|\,m\,
                    e^{(6\beta-12+3\log2)|\Lambda|}.
\]

Subtract the normalized complete densities with the actual denominators:

\[
\begin{aligned}
&\frac{\prod_pW_\beta(U_p)
       \int d\lambda\,e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}}
      {Z_m}
 -\frac{\prod_pW_\beta(U_p)
       \int d\lambda\,e^{\lambda^TCD_0(U)\lambda/2+\eta^T\lambda}}
      {Z_0}\\
&=\frac{\prod_pW_\beta(U_p)}{Z_m}
       \int d\lambda\,
        \left(e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}
             -e^{\lambda^TCD_0(U)\lambda/2+\eta^T\lambda}\right)\\
&\quad+\frac{Z_0-Z_m}{Z_m}
       \frac{\prod_pW_\beta(U_p)
       \int d\lambda\,e^{\lambda^TCD_0(U)\lambda/2+\eta^T\lambda}}
      {Z_0}.
\end{aligned}
\]

This is the same full-vector division identity audited from the pinned
November `Divide.strip_difference` in `source_transfer.md`, now with
the actual positive-mass and zero-mass overlap densities as its two
inputs. Their common Haar reference measure, vacuum projection, all
source coefficients, and two unsquared denominators have been identified
explicitly. This does not identify either input with the donor's heat
comparison or an RG output.

The massless normalized-density upper bound from `raw_full_density.md`
is `exp[(E+6 beta-12+3 log2)|Lambda|]`. Combining the preceding three
inequalities gives the explicit full-vector estimate

\[
\begin{aligned}
&\sup_U\left\|
\frac{\prod_pW_\beta(U_p)
       \int d\lambda\,e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}}{Z_m}
-\frac{\prod_pW_\beta(U_p)
       \int d\lambda\,e^{\lambda^TCD_0(U)\lambda/2+\eta^T\lambda}}{Z_0}
\right\|\\
&\le6|\Lambda|\,m\,
 e^{(E+6\beta-12+3\log2)|\Lambda|}
 \left[1+e^{(E+6\beta-12+3\log2)|\Lambda|}\right]\\
&\le\boxed{
12|\Lambda|\,m\,
 e^{2(E+6\beta-12+3\log2)|\Lambda|}}.
\end{aligned}
\]

The last step uses the already explicit nonnegative expense

\[
\begin{aligned}
E+6\beta-12+3\log2
={}&\left(21-\frac{12}{N_0}\right)\log2
 +10\log24+18\log960+4-12\log\delta
 +\frac{3\beta}{960^2}\ge0.
\end{aligned}
\]

Integrating the norm over product Haar measure obeys the same bound.
Thus the estimate also controls the difference as a measure with values
in the complete finite coefficient space, before applying any source
tests. The displayed volume and temporal-size dependence is part of the
statement; it has not been absorbed into an unspecified constant.

## 4. Gauge-dependent physical rows and finite polynomial source families

For the existing matrix `F` of `r` ordered test rows, the exterior
evaluation functional on the degree-`r` source coefficients has entries
`det F_I`, up to the fixed source-ordering sign. Its squared dual norm is
exactly

\[
\sum_{|I|=r}|\det F_I|^2=\det(FF^\dagger).
\]

This is Cauchy-Binet applied to `FF^dagger`; covariance still uses a
transpose, and no transpose/adjoint exchange is made. Hadamard's
inequality gives

\[
\sqrt{\det(FF^\dagger)}\le\prod_{j=1}^{r}\|f_j\|.
\]

The rows can depend on the same gauge configuration `U`. At each `U`
the identity applies to their actual values. Multiplication by a gauge
spectator multiplies the dual norm by its absolute value. Finite sums
and polynomially many terms are controlled by the sum of their actual
dual norms. Odd source coefficients vanish by the original fermion
parity; they are still present in the complete coefficient space and
satisfy the same comparison.

Consequently a fixed finite physical source family with polynomially
bounded row norms, gauge prefactors and term counts has, on a lattice
of side `N`, a dual norm at most `K_F N^(q_F)` once `N>=N_F`. Here
`K_F>=1`, `q_F>=0`, and `N_F` state only that source family's given
polynomial bound. They are not changes of field normalization or
couplings. The family can contain gauge-dependent smooth rows and
composites with coinciding supports. For each member, its normalized
expectation difference is bounded by

\[
12K_F N^{q_F}|\Lambda|\,m\,
 e^{2(E+6\beta-12+3\log2)|\Lambda|}.
\]

The proof applies to every coefficient on the full gauge domain. In
particular it retains sectors where the massless vacuum integrand is
zero while the inserted coefficient is nonzero. It does not require
absolute continuity with respect to the massless Pfaffian vacuum
probability; the reference measure in the vector estimate is the
original product Haar measure.

## 5. A single explicit trajectory works for every such source family

Choose the existing thermal regulator on the cubic sequence with even
`N>=2`, all four extents equal to `N`, and `|Lambda|=N^4`. At each `N`
let `beta_N>=0` be any prescribed finite gauge coupling parameter. The
following one trajectory depends on this prescribed regulator sequence
but **not** on a source family:

\[
\boxed{\begin{aligned}
m_N={}&N^{-N}\exp\!\left\{-2N^4\left[
\left(21-\frac{12}{N}\right)\log2
 +10\log24+18\log960+4\right.\right.\\
&\hspace{38mm}\left.\left.
-12\log\!\left(\min\!\left\{\frac1{3840},
                   \frac{\sin(\pi/N)}{64}\right\}\right)
 +\frac{3\beta_N}{960^2}\right]\right\}.
\end{aligned}}
\]

The bracket is nonnegative, hence `0<m_N<=N^(-N)<=1/4`. Substitution
into the already-expanded normalized-density bound cancels its
exponential factor exactly:

\[
\begin{aligned}
&12|\Lambda|\,m_N\,
 e^{2(E+6\beta_N-12+3\log2)|\Lambda|}\\
&=12N^4 N^{-N}
 e^{-2(E+6\beta_N-12+3\log2)N^4}
 e^{ 2(E+6\beta_N-12+3\log2)N^4}\\
&=\boxed{12N^{4-N}}.
\end{aligned}
\]

For every fixed source family of Section 4, the corresponding error is
therefore at most `12 K_F N^(q_F+4-N)`. Its threshold can be explicit.
Take any even integer satisfying

\[
N\ge N_F,\qquad
N\ge2,\qquad
N\ge2\bigl[q_F+4+\log_2(12K_F)\bigr].
\]

Since `log_N(12K_F)<=log_2(12K_F)` for `N>=2`, expansion of the exponent
gives

\[
\begin{aligned}
12K_F N^{q_F+4-N}
&=N^{q_F+4+\log_N(12K_F)-N}\\
&\le N^{q_F+4+\log_2(12K_F)-N}\\
&\le\boxed{N^{-N/2}}\longrightarrow0.
\end{aligned}
\]

This is a single mass trajectory for every fixed finite polynomially
bounded source list; only the displayed verification threshold depends
on the list. The stronger full coefficient-vector total-variation norm
bound `12N^(4-N)` is source independent.

If the physical side length is held fixed at `ell>0` and `a=ell/N`,
the same explicit trajectory also satisfies

\[
0<\frac{m_N}{a}\le\frac{N^{1-N}}{\ell}\longrightarrow0.
\]

This last elementary statement is about the temporary dimensionless
mass parameter relative to the lattice spacing. It does not identify
the interacting renormalized mass or supply its physical tuning condition.

## 6. Acceptance, limitations and the next supplier

The proof supplies all three unchanged C08 conditions for this regulator:
an explicit common mass trajectory, all polynomially bounded fixed
source families including gauge-dependent and saturated components, and
the full volume price before the trajectory is chosen. The complete
actual denominator is used at every step. The original field content,
admissibility factor, thermal boundary condition and source signs remain.

This is a new **same-cutoff auxiliary-mass endpoint theorem**. The
strictly massless correlations on the right can still depend on `N`
without a proved continuum limit. The small trajectory deliberately
pays the existing extensive microscopic expense; it does not remove
that expense, establish bounds at fixed physical mass, prove an
interacting all-depth RG trajectory, transfer the donor heat comparison,
or close mass protection, joint reflection positivity, C14, C18 or D01.
Its scope is narrower than an interacting massless construction and is
exactly the existing temporary-mass-removal criterion.

The next supplier is an actual compensated physical-source estimate
along a shared interacting history, rather than using the small
auxiliary mass to claim such a history already exists.
