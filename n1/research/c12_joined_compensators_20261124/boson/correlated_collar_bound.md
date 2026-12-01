# Correlated Gaussian collars with complete source envelopes

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT, GPT-6 Astra Pro, construction-audit agent.**

Wilson--Majorana C12 input, [Issue 46](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/46),
continuing parent Issue 27. Immutable scientific input:
`4afe352b91ec4deee2944fc347680fc0d9c4bc6d`, especially
[the local-center theorem](../../stage40_locality_20261124/background/zero_centered_compact_support.md)
and [the complete strong source bound](../../stage40_locality_20261124/compensator/complete_strong_source_bound.md).
This note proves an all-collar product estimate and a two-collar connected
estimate under the same correlated bosonic Gaussian. Neither estimate
factorizes that Gaussian. The strong envelope is an explicit hypothesis;
an integrated first-moment bound alone does not imply it.

## 1. Fixed coordinates, inherited constants, and statement of the input

Retain the original compact coordinates

\[
 U_e=E_e(\bar U)\exp(iu_e\cdot\sigma/2),\qquad |u_e|\le2\pi.
\]

For this estimate use `u=g phi`, keeping the exact quadratic reference
`H_0` correlated. This is the original linear rescaling, with its
Jacobian retained; it does not change the physical regulator or its
normalization. In these variables the principal compact domain is the
fixed product `|g phi_e|<=2 pi`. All Haar factors and hard indicators
remain in the local factors. No differentiation of those indicators
will be used.

The cited theorem supplies

\[
 c=\frac1{30672\pi^2},\qquad
 \alpha=\frac1{981504\pi^2}=\frac c{32},\qquad
 2c\mathbf1\le H_0\le32\mathbf1.                         \tag{1}
\]

For the application to that particular `H_0`, retain every earlier
small-curvature and coupling restriction, the signed bare-mass interval
`|m|<=1/2592`, and its explicit real coarse domain
`0<=delta<=min{g^2,1/(13250304 pi^2)}`. Here `delta` keeps its inherited
meaning as the coarse fundamental plaquette bound. Equations (1) and
(16) are not asserted outside that domain.

Each complete coarse cell has 732 real gauge coordinates. Fix a finite
collection of disjoint collars `Gamma_i`, consisting of whole cells.
Let `C_i` denote the principal block of the bosonic covariance
`H_0^{-1}` on `Gamma_i`, and let `D` be the block diagonal matrix with
blocks `C_i`. These are auxiliary finite Gaussian matrices, not a
change in the spinor charge-conjugation convention; the spinor matrix
does not occur in the proof. The dimensions are
`d_i=732|Gamma_i|` and `d=sum_i d_i`.

For the Gaussian restricted to the union of the collars put

\[
 R=D^{-1/2}(H_0^{-1})_{\cup_i\Gamma_i,\cup_i\Gamma_i}D^{-1/2}
      =\mathbf1+A,\qquad \|A\|\le q<1.                    \tag{2}
\]

Every diagonal block of `A` is zero. In particular `Tr A=0`.
The auxiliary transformation in (2) is used only to compare two
finite-dimensional Gaussian densities. The actual fields, integration
domains, source radii, and normalization factors are unchanged.

Let `F_i(phi_i)` be a polynomial in the complete retained and original
Grassmann sources, with the inherited complete submultiplicative
coefficient norm. Source coefficients and scalar factors may be complex.
Every local hard indicator or soft good/bad factor is included in `F_i`.
The hypothesis needed below is the pointwise **complete** envelope

\[
 \|F_i(\phi_i)\|_{2,\rho}
 \le \exp\left[A_i+\frac12\phi_i^TC_i^{-1}\phi_i
                         -\frac\alpha2|\phi_i|^2\right]
                 \mathbf1_{E_i}(\phi_i),                  \tag{3}
\]

where, on `E_i`,

\[
                    |\phi_i|^2\ge r^2|B_i|.               \tag{4}
\]

Here `B_i` is the prescribed set of bad centers assigned to that collar,
`r` is the existing large-field threshold, and `A_i` is its complete
source/stability cost. An arbitrary measurable factor of modulus at
most one can be absorbed into (3). All factors must depend on their
own bosonic collar variables; exterior parameters may be held fixed.
No claim is made that a source bound proved after a common fermion
integration automatically decomposes into factors of this form.

## 2. Exact density comparison at all collar orders

Let `p>1` and require `q<p-1`. The normalized joint Gaussian and the
product of its exact collar marginals obey

\[
\begin{split}
 \left\|\mathbb E_{H_0^{-1}}\prod_iF_i\right\|_{2,\rho}
 &\le
 \det(\mathbf1+A)^{-1/(2p)}
 \det\left(\mathbf1-\frac A{p-1}\right)^{-(p-1)/(2p)}
       \prod_i\left(\mathbb E_{C_i}
                            \|F_i\|_{2,\rho}^p\right)^{1/p}.
                                                               \tag{5}
\end{split}
\]

All determinants in (5) are strictly positive. This comparison retains
the exact marginal normalizers. It is an inequality, not an independence
or factorization identity.

**Proof.** In the auxiliary normalized variables `y=D^{-1/2}phi`, the
density ratio with respect to the product standard Gaussian is

\[
 f(y)=\det R^{-1/2}
        \exp[-\tfrac12y^T(R^{-1}-\mathbf1)y].              \tag{6}
\]

Set `s=p/(p-1)`. Direct Gaussian integration gives

\[
\begin{split}
 \int f^s\,d\mu_{\mathbf1}
 &=\det R^{-s/2}
             \det[sR^{-1}-(s-1)\mathbf1]^{-1/2},\\
 sR^{-1}-(s-1)\mathbf1
 &=R^{-1}\frac{p\mathbf1-R}{p-1},\\
 \|f\|_{L^s(d\mu_{\mathbf1})}
 &=\det R^{-1/(2p)}
       \det\left(\mathbf1-\frac A{p-1}\right)^{-(p-1)/(2p)}.
                                                               \tag{7}
\end{split}
\]

The matrix in the first line is positive because `R< p I`.
Apply ordinary scalar Holder to the coefficient-norm integrand.
Under the product marginal measure its `p`th power factors exactly;
this is the only factorization used. Submultiplicativity handles all
Grassmann coefficients together and proves (5).

For `|x|<=t<1`, direct integration of the derivative gives

\[
 -\log(1+x)+x\le\frac{x^2}{2(1-t)}.                       \tag{8}
\]

For negative `x`, write the left side as
`integral_0^(-x) u/(1-u) du`; for nonnegative `x` it is
`integral_0^x u/(1+u) du`. This proves (8) without a series remainder.
Apply it to the eigenvalues of `A` and of `-A/(p-1)` and use
`Tr A=0`, `Tr A^2<=d q^2`. The exact determinant factor in (5) is at most

\[
 \exp\left\{
 \frac{d q^2}{4p}
    \left[\frac1{1-q}+\frac1{p-1-q}\right]\right\}.       \tag{9}
\]

Thus the normalization cost is local in the total collar dimension and
does not contain the dimension of the exterior.

## 3. A strong-density tail that survives all correlations

Use the concrete choices

\[
 p=1+\frac\alpha{128},\qquad
 0\le q\le\frac\alpha{256},\qquad
 p\alpha-32(p-1)=\frac{3\alpha}{4}
                                      +\frac{\alpha^2}{128}>0.
                                                               \tag{10}
\]

The factor 32 is required by (1). It must not be dropped by treating
the original correlated marginal as a standard Gaussian.
Indeed `C_i>=I/32`, hence `C_i^{-1}<=32 I`, and (3) gives

\[
\begin{split}
 \mathbb E_{C_i}\|F_i\|_{2,\rho}^p
 &\le e^{pA_i}(2\pi)^{-d_i/2}\det C_i^{-1/2}
       \int_{E_i}
       \exp\left[-\frac12\phi_i^T
            \{p\alpha\mathbf1-(p-1)C_i^{-1}\}\phi_i\right]
                  d\phi_i\\
 &\le e^{pA_i}
       \left(\frac{64}{p\alpha-32(p-1)}\right)^{d_i/2}
                    e^{-[p\alpha-32(p-1)]r^2|B_i|/4}.      \tag{11}
\end{split}
\]

For the last line use `det C_i^{-1/2}<=32^(d_i/2)`, retain half the
Gaussian decay for (4), and evaluate the remaining full Gaussian
integral. In particular the same proof allows the original compact
hard domain; enlarging that domain is used only to upper-bound a
nonnegative majorant integral.

Combining (5), (9), and (11) proves

\[
\boxed{\begin{split}
 \left\|\mathbb E_{H_0^{-1}}\prod_iF_i\right\|_{2,\rho}
 \le\exp\Bigg\{\sum_i A_i
 &+\left[
 \frac{366}{p}\log\frac{64}{p\alpha-32(p-1)}
 +\frac{183q^2}{p}
       \left(\frac1{1-q}+\frac1{p-1-q}\right)
                          \right]\sum_i|\Gamma_i|\\
 &-\frac{[p\alpha-32(p-1)]r^2}{4p}\sum_i|B_i|\Bigg\}.
\end{split}}                                                  \tag{12}
\]

All source degrees and the scalar coefficient are bounded in the same
norm. No uncompensated source coefficient or Pfaffian is divided out.
Since `[p alpha-32(p-1)]/p=alpha-alpha/(4p)>=3 alpha/4`, the bad-center decay rate
in (12) is at least `3 alpha r^2/16`.

For example suppose `A_i<=A_0|Gamma_i|` and
`sum_i|Gamma_i|<=n sum_i|B_i|`. If

\[
 \frac{\alpha r^2}{16}\ge n\left[
 A_0+\frac{366}{p}\log\frac{64}{p\alpha-32(p-1)}
 +\frac{183q^2}{p}
       \left(\frac1{1-q}+\frac1{p-1-q}\right)\right],      \tag{13}
\]

then the joint integral in (12) is at most

\[
                 \exp\left[-\frac{\alpha r^2}{8}
                                      \sum_i|B_i|\right]. \tag{14}
\]

This is a simultaneous estimate for every finite collar collection.
It does not result from multiplying separately integrated collars.

## 4. An explicit sufficient separation for the actual reference

The local-center theorem gives matrix range at most `R_0=40`, in the
fine-link metric. Using the larger radius 40 in coarse-cell graph
distance is conservative and valid. Define for this estimate

\[
 q_0=1-\frac c{16},\qquad
 \mu=-\frac{\log q_0}{40}>0.
\]

The exact convergent inverse series is

\[
 H_0^{-1}=\frac1{32}\sum_{n=0}^{\infty}
                         (\mathbf1-H_0/32)^n.              \tag{15}
\]

The summand between two cell blocks at graph distance `l` vanishes
when `40n<l`, and its operator norm is at most `q_0^n`. Therefore

\[
             \|(H_0^{-1})_{xy}\|
                  \le\frac1{2c}e^{-\mu\operatorname{dist}(x,y)}.
                                                               \tag{16}
\]

If distinct collars have distance at least `R_sep`, the block Schur
test and the infinite-cover geometric sum imply

\[
 \|A\|\le\frac{16}{c}e^{-\mu R_{\rm sep}/2}
       \left(\frac{1+e^{-\mu/2}}{1-e^{-\mu/2}}\right)^4.   \tag{17}
\]

Here the off-diagonal covariance has only pairs in distinct collars.
For such a pair split the exponential in (16) into two halves, use
one for the separation and sum the other over all cells. A periodic
sum is dominated by the infinite-cover sum. The two marginal inverse
square roots in (2) together cost at most 32. This proves (17)
without a factor depending on the number or size of the collars.

In particular a finite, volume-independent integer `R_sep` with

\[
 R_{\rm sep}\ge\frac2\mu\log\left[
 \frac{4096}{c\alpha}
       \left(\frac{1+e^{-\mu/2}}{1-e^{-\mu/2}}\right)^4\right]
                                                               \tag{18}
\]

satisfies (10). This very conservative distance is not asserted to be
efficient. If enlarged collars merge, they must be treated as one
collar and their complete cardinality and source cost retained.

## 5. A connected two-collar estimate without boundary derivatives

For two collars only, retain (2)--(4) and suppose
`q<=alpha/128`. In the following estimate `beta_int` denotes only the
remaining positive quadratic integration coefficient, not the Wilson
inverse gauge coupling. Set

\[
                    \beta_{\rm int}=\alpha-\frac{32q}{1+q}
                                           \ge\frac{3\alpha}{4}>0.
\]

Then the connected integral obeys the explicit estimate

\[
\boxed{\begin{split}
 &\left\|\mathbb E_{H_0^{-1}}F_1F_2
              -(\mathbb E_{C_1}F_1)(\mathbb E_{C_2}F_2)
                                            \right\|_{2,\rho}\\
 &\quad\le
 \exp\left[A_1+A_2+\frac{d q^2}{4(1-q)}\right]
       \left(\frac{64}{\beta_{\rm int}}\right)^{d/2}
       e^{-\beta_{\rm int}r^2(|B_1|+|B_2|)/4}\,
 d\left[\frac{32q}{(1-q)^2\beta_{\rm int}}
                          +\frac{q^2}{2(1-q)}\right].
\end{split}}                                                  \tag{19}
\]

The right side vanishes at `q=0` and has a genuine inter-collar
covariance factor. Combined with (17), it supplies spatial decay at
fixed real background, with every source coefficient retained.

**Proof.** Interpolate only the covariance, `R_t=I+tA`, `0<=t<=1`.
Every `R_t` is positive and has the same two diagonal marginal
covariances. Its normalized density `f_t` satisfies

\[
 \partial_t f_t(y)=\frac12 f_t(y)
       [y^TR_t^{-1}AR_t^{-1}y-\operatorname{Tr}(R_t^{-1}A)].
                                                               \tag{20}
\]

The complete source factors, hard domains and soft weights are held
fixed. Since `Tr A=0`,

\[
 \begin{split}
 |\operatorname{Tr}(R_t^{-1}A)|
 &=t|\operatorname{Tr}(R_t^{-1}A^2)|
                                      \le\frac{d q^2}{1-q},\\
 |y^TR_t^{-1}AR_t^{-1}y|
 &\le\frac{q}{(1-q)^2}|y|^2
                                      \le\frac{32q}{(1-q)^2}|\phi|^2.
 \end{split}                                                   \tag{21}
\]

The last inequality uses `D^{-1}<=32 I`. Equations (3), (8), and
`R_t^{-1}>=I/(1+q)` bound the density times the product source norm by

\[
 e^{A_1+A_2+dq^2/[4(1-q)]}
 (2\pi)^{-d/2}32^{d/2}e^{-\beta_{\rm int}|\phi|^2/2}
                              \mathbf1_{E_1}\mathbf1_{E_2}.
                                                               \tag{22}
\]

Keep half the exponent for the bad-center condition. The remaining
Gaussian has covariance `2 I/beta_int`, so the integral of `|phi|^2`
is exactly `2d/beta_int` times its normalization. Inserting (21) into
(20), integrating `t` from zero to one, and evaluating that Gaussian
gives (19). At `t=0` the two exact marginals are independent, so the
subtracted term is precisely the product shown in (19). The integrable
majorant in (22), with its quadratic factor, justifies differentiation
under the integral even when the source factors contain hard indicators.

## 6. Exact scope and remaining joining problem

The new statements are (5), (12), and (19), with the actual-reference
separation condition (18). Their hypotheses include a complete
pointwise source envelope. The existing integrated one-collar estimate
is insufficient to assert that hypothesis without its pre-integration
stability argument, all scalar compensators, and actual source shifts.

These results remove an independence assumption for the stated
correlated Gaussian and allow non-smooth local compact domains.
[The separate all-order extension](connected_cumulants.md) proves
connected tree bounds under the same complete envelope, together with
real and complete-integrand-coefficient soft-weight tails at a frozen
reference law. Both notes retain their explicit conditional scope.
They do not give the analytic coarse coefficient norm of the changing
covariance measure, a uniformly supported logarithm after all bosonic
and fermionic contractions, or the later-depth scalar compensator
theorem. The blocks `C_i` themselves can depend on exterior coarse
fields. No finite-support claim about that dependence is inferred
from (16).

The next construction step must retain covariance background atoms
while establishing the complete mixed connected expansion. No C12/C13
completion or score change follows from this partial joining result.

## 7. Finite replay

`verify_correlated_collars.py` checks exact rational Gaussian covariance
and normalization identities, strict positive matrices at both Holder
exponents, nonfactorization of three complete-cell quadratic controls,
and the 732-coordinate dimensional multipliers. The analytic proof
above establishes its stated volume-independent inequalities; the
finite replay does not certify them by sampling.
