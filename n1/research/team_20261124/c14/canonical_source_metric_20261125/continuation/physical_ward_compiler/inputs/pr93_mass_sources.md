# Complete local mass sources in the physical Wilson trace

25 November 2026. Task [#92](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/92),
`C14-intrinsic-linear-covariance-20261125`, Wilson--Majorana route;
canonical input `8316bf4e302d1e3c734f433907e174c983628666`.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro,
`ward_research` agent. This is a bounded C14/B08 source result, with no
milestone completion claim.
The explicit polar-factor check of the half-conjugation below was
contributed by the coordinating `/root` agent during review.

The original scalar mass is allowed to vary at any finite set of spacetime
sites. The resulting **complete** normalized polynomial has an explicit
coefficient majorant, including saturation at all twelve Majorana
components per site. The constants depend on the mass-source support and
degree, but not on total volume, spacing, coupling, or separation of the
marked sites. No background Pfaffian is divided out.

## 1. Exact input and physical normalization

Use the compact four-dimensional SU(2) Wilson gauge law and its complete
adjoint Majorana field. Spatial spinors are periodic, temporal spinors are
antiperiodic, and temporal gauge holonomies remain integrated. The bare
mass is real with `m > -1`; in particular the established common interval
`|m| <= 1/2592` is included. The result is at finite cutoff; no continuum
mass matching is assumed.

We use the notation of the following pinned sources.

- [Canonical signed-mass density, equations (1)--(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/724a2c5c7779f23ca1ae4438220ff155008e53eb/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md),
  blob `5505e61ed4326ebadd3e537e5408bbbfdee324da`.
- [Exact source map, sections 2--5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md),
  blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`.
- [Physical-resolution full-source bound, equations (1)--(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md),
  blob `f80e63cbe3f457d5cfd8ad9bb3bb58cbdbe28d77`.
- [PR #75 mass polynomial and convexity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/mass_convexity.md),
  blob `fff2a65b9b06e07de6a0fae4e316beab04e764ea`.
  This prior derivation is attributed to Claude Code, `claude-fable-5-2`,
  under the same human operator. Its global positive-polynomial argument
  motivated the local coefficient estimate here; we do not edit or claim
  its Issue #15 file scope.

On a spatial slice with `V_s` sites the canonical coherent space has
`q = 6 V_s` complex modes. These are an invertible rewriting of the
`12 V_s` original Grassmann components, with no spin, color, or occupation
sector removed. The same scalar mass multiplies all six coherent modes at
one spatial site. With the fixed temporal overlap equal to one,

\[
 B_m=(m+4)1-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),\qquad
 A_{\rm can}=\frac{i}{2}\sum_{i=1}^3
                  (\epsilon\sigma_i)(T_i-T_i^\dagger),
\]
\[
 F_m^{\rm can}
 =e^{-c^TA_{\rm can}c/2}\det B_m\,\Gamma(B_m^{-1})
       e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
 \tag{1}
\]

The pairing matrices in (1) are independent of the mass, including when
the scalar mass is allowed to depend on the site and time. The original
normalization is retained: `B_hopping = 2 kappa B_m`,
`A_hopping = 2 kappa A_can`, and
`F_kappa = (2 kappa)^(6 V_s) F_m^can`. We use the canonical density (1),
so a change of mass is not accompanied by a change of coherent overlap
or an extra hopping-parameter Jacobian.

As in PR #75, `x = 1+m`. Write `delta_y` for an external complex shift
of the original scalar mass at the spacetime site `y`. Thus the action
is changed by exactly

\[
 \frac12\sum_y\delta_y\lambda_y^TC\lambda_y.
 \tag{2}
\]

`Z(m+delta)` denotes this unnormalized finite Berezin integral, with all
other parameters and measures fixed; `Z(m)>0` is the original physical
thermal partition. For `k_y` in `{0,...,6}`, brackets
`[product_y delta_y^(k_y)]` select a polynomial coefficient, including
the factorial already supplied by the exponential of (2).

## 2. One-slice coefficients, their signs, and their order bound

First give a separate mass shift to each of the canonical modes at one
slice. This is an intermediate coefficient calculation; physical scalar
sources identify the six shifts at each site. In canonical variables the
mass insertion is `bar(psi)_i psi_i`, and its source exponential is

\[
 \prod_i(1-\delta_i\bar\psi_i\psi_i).
 \tag{3}
\]

The exact coherent source map, with its original Grassmann ordering,
gives the coefficient for an ordered subset `I = {i_1<...<i_k}` as

\[
 [\prod_{i\in I}\delta_i]F_{m+\delta}^{\rm can}
   =c_{i_1}\cdots c_{i_k}F_m^{\rm can}
                         c_{i_k}^\dagger\cdots c_{i_1}^\dagger.
 \tag{4}
\]

The sign in (4) is essential. Reordering the coefficient of (3) into all
`psi` factors followed by all `bar(psi)` factors contributes
`(-1)^(k(k-1)/2)` after the `(-1)^k` from (3) is included. Reversing the
creation operators into adjoint order contributes the same sign. Their
product is one. For `k=1`, the coefficient is `c_i F c_i^dagger`; for
`k=2`, it is `c_i c_j F c_j^dagger c_i^dagger`. These are positive
operators. Every degree through `k=q` is present.

For completeness the exact half-conjugation calculation also gives a
sharp bound. The conjugation matrix on all annihilation operators
followed by all creation operators is, in the canonical convention,

\[
 S=\begin{pmatrix}1&A_{\rm can}^\dagger\\0&1\end{pmatrix}
   \begin{pmatrix}B_m&0\\0&B_m^{-T}\end{pmatrix}
   \begin{pmatrix}1&0\\A_{\rm can}&1\end{pmatrix},
\]
\[
 S^{-1}
 =\begin{pmatrix}1&0\\-A_{\rm can}&1\end{pmatrix}
   \begin{pmatrix}B_m^{-1}&0\\0&B_m^T\end{pmatrix}
   \begin{pmatrix}1&-A_{\rm can}^\dagger\\0&1\end{pmatrix}.
 \tag{5}
\]

The upper diagonal block of `S^(-1)` is exactly `B_m^(-1)`. The
half-conjugated annihilation rows therefore obey

\[
 \left\{(F_m^{\rm can})^{-1/2}c_i(F_m^{\rm can})^{1/2},
              (F_m^{\rm can})^{1/2}c_j^\dagger(F_m^{\rm can})^{-1/2}
       \right\}
 =(B_m^{-1})_{ij}1 .
 \tag{6}
\]

An explicit polar-factor calculation verifies this block argument.
Use the existing `E` and `G` of the mass-convexity input, so that
`F_m^can = E G E^dagger`, `E=exp(-c^T A_can c/2)` and
`G=det B_m Gamma(B_m^(-1))`. The finite matrix
`U=(F_m^can)^(-1/2) E G^(1/2)` is unitary because

\[
 UU^\dagger=(F_m^{\rm can})^{-1/2}EGE^\dagger
                          (F_m^{\rm can})^{-1/2}=1.
\]

Its factors are invertible, so also `U^dagger U=1`. Every `c_i`
commutes with the annihilation quadratic `E`. Exterior second
quantization gives

\[
 G^{-1/2}c_iG^{1/2}
   =\sum_j(B_m^{-1/2})_{ij}c_j,
\]
\[
 \begin{split}
 U(G^{-1/2}c_iG^{1/2})U^\dagger
  &=(F_m^{\rm can})^{-1/2}E c_iG E^\dagger
                                      (F_m^{\rm can})^{-1/2}\\
  &=(F_m^{\rm can})^{-1/2}c_iEGE^\dagger
                                      (F_m^{\rm can})^{-1/2}\\
  &=(F_m^{\rm can})^{-1/2}c_i(F_m^{\rm can})^{1/2}.
 \end{split}
\]

The ordinary canonical anticommutator of these rows is therefore
`B_m^(-1/2) B_m^(-1/2) = B_m^(-1)`, proving (6) in the full
Fock space without estimating a pairing-dependent condition number.

Their mutual anticommutators without adjoints are zero, by similarity
from the original canonical anticommutation relations. Gram--Schmidt
on these rows shows that the squared norm of their ordered product on
`I` is at most the principal Gram determinant
`det((B_m^(-1))_(I,I))`: at each step the already-used annihilator terms
drop out, and each remaining normalized annihilator has norm at most
one. Also

\[
 B_m=x1+\frac12\sum_{i=1}^3(T_i-1)^\dagger(T_i-1)\ge x1,
 \qquad
 \det((B_m^{-1})_{I,I})\le x^{-|I|}.
 \tag{7}
\]

Insert (6)--(7) into (4) and conjugate by `(F_m^can)^(-1/2)` on
both sides. For scalar physical shifts, there are exactly
`product_y binom(6,k_y)` choices of the `k_y` mode labels at the
marked spatial sites on this slice. Consequently

\[
 0\le
 [\prod_y\delta_y^{k_y}]F_{m+\delta}^{\rm can}
 \le
 \left[\prod_y {6\choose k_y}x^{-k_y}\right]F_m^{\rm can}.
 \tag{8}
\]

This proves all coefficients at once. At `k_y=6`, the original mass
insertion uses all twelve Majorana generators at site `y`; (8) does
not discard that saturated coefficient.

There is a second polynomial verification of (8). The occupied-degree
`r` block of `det B Gamma(B^(-1))` is a fixed complementary-exterior
conjugate of `wedge^(q-r) B^T`, by the complementary-minor identity.
Factor the positive matrix
`B = W_s + sum_y x_y P_y` as a matrix times its adjoint, where `P_y`
has exactly six orthonormal coordinate columns and `W_s >= 0`.
Cauchy--Binet expresses every exterior block as a sum of rank-one
positive matrices weighted by monomials in the `x_y`. No column can
occur twice; the degree at each site is at most six. Expanding those
monomials at `x_y=x` gives (8) because
`binom(j_y,k_y) <= binom(6,k_y)` whenever `j_y <= 6`.
The pairing factors in (1) are a common congruence and preserve this
operator order.

## 3. Noncommuting times and the original physical denominator

Let `K` be the original positive gauge convolution, `v` the spatial
Wilson multiplication, and `P` the Gauss projection. On the physical
Hilbert space put

\[
 T=P K^{1/2}v F_m^{\rm can}K^{1/2}P,\qquad
 Z(m)=\operatorname{Tr}_{\rm physical}T^{N_t}>0.
 \tag{9}
\]

This transfer has the same physical nonzero spectrum as the source
theorem's density-centered transfer. More strongly, for **different**
slice masses the coherent kernels give the ordered identity

\[
 Z(m+\delta)=\operatorname{Tr}_{\rm physical}
   \prod_{t=0}^{N_t-1}
       \bigl(P K^{1/2}vF_{m+\delta(t)}^{\rm can}K^{1/2}P\bigr).
 \tag{10}
\]

Indeed successive adjacent `K^(1/2)` factors combine into the unchanged
`K`, and trace cyclicity combines the last pair. This gives the original
time-ordered coherent integral, not a product of slice eigenvalues.
The Gauss projection commutes with every factor because each physical
scalar mass source is gauge invariant. Equation (10) is polynomial in
all `delta_y`: after its equality on real positive slice masses, it
therefore holds for all complex shifts as well. The physical thermal
seam and the temporal holonomy are those of (9).

For any selected coefficient at time `t`, (8) and congruence give
`0 <= T_t^[k] <= c_t T`, where
`c_t = product_(y on t) binom(6,k_y) x^(-k_y)`. The quadratic-form
bound implies

\[
 T_t^{[k]}=T^{1/2}C_tT^{1/2},\qquad 0\le C_t\le c_t1 .
 \tag{11}
\]

To see the bounded extension when `T^(-1)` is unbounded, define the
quadratic form of `T^(-1/2) T_t^[k] T^(-1/2)` first on the range of
`T^(1/2)`. Its bound by `c_t` extends uniquely to the closure of that
range; set it to zero on the kernel. Thus (11) does not assume a
bounded inverse for the physical transfer.

After cycling the half powers, the coefficient in (10) is a trace of
`C_0 T C_1 T ... C_(N_t-1) T`. Schatten Hölder with exponent `N_t`
on each `T`, and operator norm on each `C_t`, gives

\[
 \left|\operatorname{Tr}_{\rm physical}
                  C_0T\cdots C_{N_t-1}T\right|
 \le\left(\prod_t c_t\right)
                  \|T\|_{N_t}^{N_t}
 =\left(\prod_t c_t\right)Z(m).
 \tag{12}
\]

We have not asserted positivity of the trace of three or more positive
insertions. Such traces need not be nonnegative real numbers and can
even be complex for abstract positive factors; (12) is the needed
absolute bound. Both the trace and its denominator use precisely the
same physical Hilbert space, so no charged-sector partition ratio or
absolute-Pfaffian ensemble has entered.

## 4. Complete normalized coefficients and a complex neighborhood

Equations (8)--(12) prove

\[
 \boxed{
 \left|[\prod_y\delta_y^{k_y}]
                   \frac{Z(m+\delta)}{Z(m)}\right|
 \le\prod_y{6\choose k_y}(1+m)^{-k_y}.}
 \tag{13}
\]

For arbitrary nonnegative `r_y`, summing every coefficient gives

\[
 \boxed{
 \sum_{(k_y)}\left(\prod_y r_y^{k_y}\right)
    \left|[\prod_y\delta_y^{k_y}]
                   \frac{Z(m+\delta)}{Z(m)}\right|
 \le\prod_y\left(1+\frac{r_y}{1+m}\right)^6.}
 \tag{14}
\]

The constant term equals one. In particular

\[
 \left|\frac{Z(m+\delta)}{Z(m)}-1\right|
 \le\prod_y\left(1+\frac{|\delta_y|}{1+m}\right)^6-1.
 \tag{15}
\]

If the product on the right before subtracting one is less than two,
the complex mass-deformed partition has no zero. For `s` marked sites,
a common radius `r` is sufficient when

\[
 0\le r<(1+m)(2^{1/(6s)}-1).
 \tag{16}
\]

This neighborhood is independent of the ambient volume, separation,
coupling and spacing for a fixed number of marked sites. A convenient
inhomogeneous sufficient condition is

\[
 \sum_y|\delta_y|<\frac{1+m}{6}\log2,
 \tag{17}
\]

because `log(1+u) <= u` for `u >= 0`. These are local-mass source
neighborhoods about the **original normalized physical** theory, even
if some fixed-background Majorana matrices have zero Pfaffian.

For real `delta_y >= 0` the one-slice expansion also shows that every
single-time coefficient has nonnegative physical expectation. This
extra sign assertion is restricted to sources on a common time slice;
the all-time statement remains the absolute estimate (13).

## 5. Mixed original fermionic sources, including contacts

The same estimate controls mass-source coefficients together with the
already established slice-local physical source algebra. At each time
combine all coincident original fermionic insertions into one polynomial
before mapping them. For a normal-ordered canonical monomial, its
coefficient map is

\[
 F_m^{\rm can}[\psi_{i_1}\cdots\psi_{i_r}
                        \bar\psi_{j_1}\cdots\bar\psi_{j_s}]
 =c_{i_1}\cdots c_{i_r}F_m^{\rm can}
                        c_{j_1}^\dagger\cdots c_{j_s}^\dagger,
 \tag{18}
\]

with the inherited Grassmann permutation signs. The original
dimensionless Majorana normalization is already canonical; the
`sqrt(2 kappa)` factors in converting each original field cancel the
source-map powers exactly, as in the physical-resolution source proof.
Differentiating (18) replaces its middle density by the positive
coefficient in (8); it does not multiply separately mapped coincident
fields.

Conjugation of that middle coefficient by `(F_m^can)^(-1/2)` costs
at most `product_y binom(6,k_y) x^(-k_y)`. All annihilation factors
to its left and creation factors to its right are bounded by exactly
the original half-conjugation proof. Consequently each mixed
coefficient satisfies the previous physical-source majorant,
multiplied by the right side of (13).

In particular on `|m| <= 1/2592`, for the original physical slice or
spacetime smears `Phi_(j,a)` and their original seminorms from equations
(10)--(13) of the physical-resolution theorem,

\[
 \left|[\prod_y\delta_y^{k_y}]
 \frac{\displaystyle\int e^{-S(m+\delta)}
                    \prod_{j=1}^r{}^{\rm ordered}\Phi_{j,a}}
      {Z(m)}\right|
 \le\left[\prod_y{6\choose k_y}(1+m)^{-k_y}\right]
       \left(\frac{\sqrt{18145}}9\right)^r
             \prod_{j=1}^r\|f_j\|_{a,1;2,\infty}.
 \tag{19}
\]

For products of slice-local bounded gauge coefficients, include their
supremum factors or their established projective sum. The transfer
word proof can be applied to the density-centered transfer after
putting the mixed local source map between its factors; this avoids
any assumption that fermionic insertion maps commute with the
kinetic convolution. All odd signs, full color rows and coincident
contacts are retained.

Summing (19) over the complete original exterior-source polynomial
and all scalar-mass powers multiplies the right side of equation (14)
of the physical-resolution theorem by the product in (14) above.
There is no truncation to two-fermion responses, Gaussian backgrounds,
or nonsaturated degrees. Dividing by `Z(m+delta)` is also allowed in
the domain (15), with the additional factor

\[
 \left[2-\prod_y\left(1+\frac{|\delta_y|}{1+m}\right)^6\right]^{-1}.
 \tag{20}
\]

## 6. The exact remaining obstruction

For a spatially uniform change at every one of `V` spacetime sites,
(14)--(16) become

\[
 \sum_{k=0}^{6V}r^k
 \left|[\delta^k]\frac{Z(m+\delta)}{Z(m)}\right|
 \le\left(1+\frac r{1+m}\right)^{6V},\qquad
 r<(1+m)(2^{1/(6V)}-1).
 \tag{21}
\]

The loss with the support size is explicit. The bound on the first
uniform derivative is `6V/(1+m)`; this does not prove a nonzero
derivative of the soft-mass Ward ratio, or a lower bound for its probe
determinant. Thus H1--H6 of PR #75 remain open.

A fixed physical support generally contains more lattice sites as the
spacing decreases. In the original physical mass convention a scalar
source `j` gives `delta_y = a j(ay)`. Its complete envelope obeys only

\[
 \log\prod_y\left(1+\frac{a|j(ay)|}{1+m}\right)^6
 \le\frac{6}{(1+m)a^3}
             \left(a^4\sum_y|j(ay)|\right).
 \tag{22}
\]

Thus the source neighborhood for a fixed number of sites is not a
renormalized composite bound on a fixed physical region. Neither a
vacuum subtraction nor a scalar composite counterterm has been
silently removed in (22).

Nor does (19) control the supremum over all bounded **joint spacetime**
gauge spectators or a conditional coarse-gauge source norm. The
slice/projective restriction is exactly the one in the imported
physical-source theorem. In particular the empty coefficient of
the full gauge-absolute norm still contains `Z_abs(m)/Z(m)`, as in
the signed-mass input. We have proved an extension of a controlled
same-measure source algebra, not substituted it for C14's full
acceptance statement. No interacting critical trajectory, nonlinear
next-input membership, supercharge algebra, or continuum construction
is inferred.

## 7. Verification scope

`verify_local_mass_sources.py` checks the complete 64-dimensional Fock
space of six coherent modes, hence twelve real Grassmann generators,
with nonzero pairing and a non-diagonal positive one-particle matrix.
It checks the canonical source coefficient signs, every local mass
degree through saturation, the complementary-exterior identity, the
binomial coefficient budget, and a noncommuting multi-time trace
bound. It also retains a small exact counterexample to positivity of
the trace of three positive operators, which explains the use of
Hölder in (12).

That finite matrix is an algebraic test of the proof's identities,
not a replacement Wilson gauge measure. Uniformity over the original
compact gauge theory follows from (1)--(20), the existing exact
transfer/source theorem, and `B_m >= (1+m)1`. The recorded certificate
states precisely the checks actually executed. Separate AI review
is required before this packet is used as assessed research evidence.
