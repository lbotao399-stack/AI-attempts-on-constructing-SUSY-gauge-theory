# Exact center-sign sum and actual local Haar tensors

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Author: `/root/signed_haar_38`. Input: PR 225,
`478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`.
This is a finite-regulator method result. It does not calculate a nonzero
physical integrated Ward numerator or exclude the physical response
determinant at an admissible mass.

## 1. Original measure and the exact change of variables

The source normalization is the frozen
[current and Ward identity](inputs/current_and_ward.md), equations (1),
(2), (4), (19), and (21). The separated readouts, the two spinor traces,
and their complete mass response are the frozen
[original condition](inputs/original_condition.md), equations (2.1),
(3.1), and (3.2). Throughout, `3 | N`, `N >= 36`, `t = N/3`, and
`|m| <= 1/2592`. Every gauge link, the full Majorana field, and all four
spinor outputs are retained. The thermal seam and both original arcs
are unchanged.

There are `4 N^4` positively oriented links and `6 N^4` unoriented
elementary plaquettes. For each such plaquette write

\[
x_p=\frac12\operatorname{tr}_{\mathbf 2}U_p,
\qquad -1\le x_p\le1.
\]

The exact Wilson weight is

\[
\exp[-S_W/g^2]
=e^{-6\beta N^4}\exp\!\left(\beta\sum_p x_p\right),
\qquad \beta=4/g^2.
\tag{1}
\]

Choose a sign `z_e` equal to `1` or `-1` on each original link, and
let `z_p` be the product of its four boundary link signs. The change of
variables `U_e -> z_e U_e` preserves product Haar measure and gives

\[
\operatorname{Ad}(z_eU_e)=\operatorname{Ad}(U_e),\qquad
D_W(m;zU)=D_W(m;U),\qquad
x_p(zU)=z_px_p(U).
\tag{2}
\]

If a clover leaf is based elsewhere or traversed backwards, its
character is still `z_p`; adjoint conjugations and the reversal of
orientation do not change this character. In particular, a single
leaf of the original curvature obeys

\[
F_p=\frac{U_p-U_p^{-1}}8,\qquad F_p(zU)=z_pF_p(U).
\tag{3}
\]

Every complementary Pfaffian of the original fermion matrix before
multiplying the curvature source rows, every mass insertion
`Sigma = (1/2) sum_x lambda_x^T C lambda_x`, and every adjoint
transport is center invariant. Therefore, for any particular pair
of curvature leaves `p,q` in one original two-source readout, the
gauge weight can be replaced, exactly under the original integral,
by

\[
e^{-6\beta N^4}2^{-4N^4}
\sum_{z_e\in\{-1,1\}}
 z_pz_q\exp\!\left(\beta\sum_r z_rx_r\right).
\tag{4}
\]

This is a finite average of changes of variables of the complete
integral. No link variable, source coefficient, or retained singular
chart is removed. The clover sum, the timeslice sum, the two original
spinor traces, and the original signs are performed in full.

For the equivalent surface formula, `S` denotes a subset of the
original plaquettes. Its boundary is the set of links occurring an
odd number of times among their four boundaries. The notation
`p+q` in that boundary means this same addition modulo two. Expanding
each exponential as `cosh(beta x_r)[1+z_r tanh(beta x_r)]` gives

\[
\begin{split}
&2^{-4N^4}\sum_{z_e}z_pz_q
       \exp\!\left(\beta\sum_rz_rx_r\right)\\
&\quad=\prod_r\cosh(\beta x_r)
 \sum_{\substack{S\text{ a plaquette subset}\\
                 \partial S=\partial(p+q)}}
                  \prod_{r\in S}\tanh(\beta x_r).
\end{split}
\tag{5}
\]

Indeed, the average of a product of the independent link signs is one
when every link exponent is even and zero otherwise. All factors in
(5), including their signs, remain inside the remaining original
Haar and Berezin integrations. The traces `x_r` need not be positive,
so (5) does not give an orientation for the physical mixed pairing.

For the physical numerator

\[
P=\widehat s_2\widehat\tau_1-
  \widehat s_1\widehat\tau_2
\tag{6}
\]

and the physical determinant

\[
\widehat\delta=
 \widehat c_1\widehat\tau_2-
 \widehat c_2\widehat\tau_1,
\tag{7}
\]

each factor carries its own original gauge history and its own sign
sum (4). Multiplying the two independent sums is required. Reusing
one sign history for the product would calculate a different integral.
The four independent histories required by a squared residual are
likewise retained. The common normalization is exactly
`(Z_N c_2)^2 = (widehat c_2)^2`.

## 2. Exact lowest gauge-weight coefficients of the original readouts

Here `[beta^j]` means the coefficient in the Taylor series in `beta`
at zero, after removing the known scalar in (1). The six complete
unnormalized readouts are entire functions of `beta` at each finite
`N`: the Berezin integration is a finite polynomial and the compact
gauge integral is uniformly dominated on each compact complex
`beta` set. They remain polynomials in the original bare mass.

The clover probe at time zero uses links in time slices
`{N-1,0,1}`. Curvature leaves at `t`, `t-1`, and `t+1` lie in the
corresponding three-slice neighborhoods. Since `t=N/3 >= 12`, the
probe leaves and all sink leaves are distinct and have disjoint link
support, for every original spatial translate.

Two distinct elementary plaquettes share at most one unoriented link
when `N >= 36`. A nonempty plaquette subset with zero boundary and
at most four faces is impossible: after choosing one of its faces,
each of its four distinct boundary edges needs a different other
face. There would have to be at least five faces. Consequently,

\[
\begin{aligned}
2^{-4N^4}\sum_{z_e}z_pz_q&=0,\\
2^{-4N^4}\sum_{z_e}z_pz_qz_r&=0,\\
2^{-4N^4}\sum_{z_e}z_pz_qz_rz_s
&=\begin{cases}
1,&(r,s)=(p,q)\text{ or }(q,p),\\
0,&\text{otherwise}.
\end{cases}
\end{aligned}
\tag{8}
\]

Repeated plaquettes cancel in pairs in this argument. The two
surviving orders in the last line cancel the `1/2!` Taylor factor.
Thus, for each of the original six readouts,

\[
\begin{aligned}
[\beta^0]\big(e^{6\beta N^4}\widehat c_i\big)
&=[\beta^1]\big(e^{6\beta N^4}\widehat c_i\big)=0,\\
[\beta^0]\big(e^{6\beta N^4}\widehat s_i\big)
&=[\beta^1]\big(e^{6\beta N^4}\widehat s_i\big)=0,\\
[\beta^0]\big(e^{6\beta N^4}\widehat\tau_i\big)
&=[\beta^1]\big(e^{6\beta N^4}\widehat\tau_i\big)=0,
\qquad i=1,2.
\end{aligned}
\tag{9}
\]

Their exact coefficient of order two is the complete zero-gauge-action
Haar and Berezin readout, with each of its two curvature leaves
replaced by `x_p F_p`. This replacement has the exact matrix form

\[
x_pF_p
=\frac{U_p^2-U_p^{-2}}{16}.
\tag{10}
\]

To verify (10), use the SU(2) identity
`U_p+U_p^{-1}=tr(U_p) 1` and multiply it by
`(U_p-U_p^{-1})/16`. Equation (10) is applied leaf by leaf in all
four clover terms; it is not a replacement by a continuum curvature.
The full Wilson Majorana Pfaffian and the original source rows are
still integrated. No value for that remaining full coefficient is
assigned here.

It follows directly from (6), (7), and (9) that

\[
[\beta^j]\big(e^{12\beta N^4}P\big)
=[\beta^j]\big(e^{12\beta N^4}\widehat\delta\big)=0,
\qquad j=0,1,2,3,
\tag{11}
\]

while the order-four coefficients are exactly the two products of
the order-two coefficients prescribed by (6) and (7). This reduction
preserves the two independent complete integrations. It does not
show either order-four coefficient is nonzero or signed.

The explicit cubic term in `B_0` has coefficient
`g^2/4 = 1/beta`. Equations (9) and (10) are therefore not claimed
term by term for the separate contributions to `B_0`. At `beta>0`,
the entire original Haar/Berezin Ward identity is first retained,
including the cubic term and all insertion contacts. It gives

\[
\widehat b_i=-\widehat s_i-m\widehat c_i.
\tag{12}
\]

Only after that complete integration by parts does (12) give the
analytic continuation and the cancellations of its complete sum.
Omitting the explicit `1/beta` term before integration would not
justify this conclusion.

## 3. A nonzero local Haar tensor, with its exact normalization

For this local calculation, write one plaquette holonomy in the
standard SU(2) coordinates

\[
U=q_0\mathbf 1+i\sum_{a=1}^3q_a\sigma_a,
\qquad \sum_{a=0}^3q_a^2=1.
\tag{13}
\]

Normalized Haar measure is the uniform probability measure on this
unit three-sphere. Its exact moments follow by integrating
`exp(-sum_a y_a^2) prod_a y_a^(2 n_a)` in Cartesian and polar
coordinates in four real dimensions:

\[
\int\prod_{a=0}^3q_a^{2n_a}\,dU
=\frac{\prod_{a=0}^3(2n_a-1)!!}
       {2^{\sum_an_a}(\sum_an_a+1)!}.
\tag{14}
\]

Here `(-1)!!=1`; a monomial with any odd exponent integrates to
zero. The normalization follows from
`int_R^4 exp(-|y|^2) dy = pi^2` and the radial integral `1/2`,
which give sphere area `2 pi^2`. In particular,

\[
\int q_a^2\,dU=\frac14,
\qquad
\int q_a^2q_b^2\,dU=\frac1{24}\quad(a\ne b),
\qquad
\int q_a^4\,dU=\frac18.
\tag{15}
\]

The color normalization is exactly the original
`T_a=-i sigma_a/2`. Therefore

\[
F_p=\sum_aT_aF_p^a,
\qquad F_p^a=-\frac12q_a,
\qquad x_p=q_0.
\tag{16}
\]

The adjoint matrix acts on the full three-dimensional color space.
Its entries, used here only to evaluate the color integral, are

\[
(\operatorname{Ad}U)_{bc}
=\left(q_0^2-\sum_{a=1}^3q_a^2\right)\delta_{bc}
 +2q_bq_c+2q_0\sum_a\epsilon_{bca}q_a.
\tag{17}
\]

The matrix `ad(T_a)` is defined by the commutator with `T_a` on
this color space; in the same convention its entries are
`-epsilon_bca`. Equations (14)–(17) give the fully integrated tensor

\[
\boxed{\displaystyle
 \int dU\,x_pF_p^a\operatorname{Ad}(U_p)
 =\frac1{24}\operatorname{ad}(T_a)}.
\tag{18}
\]

All terms in (17) except its last term have a vanishing odd moment;
the last gives
`-sum_d epsilon_bcd int q_0^2 q_a q_d = -epsilon_bca/24`.
The other exact local covariances are

\[
\begin{aligned}
\int dU\,F_p^a\operatorname{Ad}(U_p)&=0,\\
\int dU\,F_p^aF_p^b&=\frac1{16}\delta_{ab},\\
\boxed{\displaystyle
\int dU\,(x_pF_p)^a(x_pF_p)^b
=\frac1{96}\delta_{ab}}.&&
\end{aligned}
\tag{19}
\]

Equation (18) is an actual nonzero Haar integral with the original
clover-leaf normalization. It is a color tensor at one plaquette.
It is not the scalar obtained after contraction with the remaining
Pfaffian and both separated source histories. In particular,
`ad(T_a)` is a real antisymmetric matrix; a quadratic contraction
with the same real color vector is zero, and exchanging two distinct
real color vectors reverses the bilinear contraction. The local
tensor does not orient that remaining physical scalar.

## 4. Complete local four-spinor row Gram calculation

At one site there are six curvature planes and four clover leaves
per plane. Each of the 24 leaves uses two of the eight links incident
on the site and two links not incident on it. These 48 outer links
are pairwise distinct for `N >= 36`. Conditional on the eight
incident links, the 24 holonomies are therefore independent Haar
variables: each depends on its own disjoint pair of outer links,
and multiplying a Haar variable by fixed group elements preserves
Haar measure. This integrates all 56 original links in this local
neighborhood. It imposes no relation among them.

For each fixed curvature plane, summing its four leaves gives,
from (19), covariance `delta_ab/4` for the original clover and
`delta_ab/24` after the leaf dressing (10). Covariances between
different planes vanish in this bare local Haar integral.

The row of `chi` maps the full three-color four-spinor field at the
site to all four output spinor positions. Write that already
specified row as `F_chi`, as in the source-bound input. The Euclidean
Clifford identity gives
`(gamma_mu gamma_nu)(gamma_mu gamma_nu)^dagger = 1_4`
for each of the six distinct planes. Thus the complete matrix
integrals, with no spinor readout omitted, are

\[
\begin{array}{c|cc}
\text{row times its Hermitian adjoint}
 &\text{original clover}&\text{leaf dressing (10)}\\ \hline
F_\chi F_\chi^\dagger
 &6\cdot3\cdot\dfrac14\,\mathbf 1_4=\dfrac92\mathbf 1_4
 &6\cdot3\cdot\dfrac1{24}\,\mathbf 1_4=\dfrac34\mathbf 1_4\\[2mm]
F_{S_0}F_{S_0}^\dagger
 &\dfrac92\mathbf 1_4&\dfrac34\mathbf 1_4\\[2mm]
F_{T_0}F_{T_0}^\dagger
 &3\cdot3\cdot\dfrac14\,\mathbf 1_4=\dfrac94\mathbf 1_4
 &3\cdot3\cdot\dfrac1{24}\,\mathbf 1_4=\dfrac38\mathbf 1_4.
\end{array}
\tag{20}
\]

The bare local mixed matrix between the electric and magnetic rows
is zero, because their curvature-plane covariances vanish. The
original relation

\[
S_0=\gamma_0(\chi^B-\chi^E),\qquad
T_0=\gamma_0\chi^E
\tag{21}
\]

is unchanged by (4) or (10). In the full Ward numerator its
electric-electric antisymmetric product cancels as before, leaving
the electric-magnetic covariance with its two independent histories.
The local integral (20) does not contain the physical Pfaffian,
gauge weight, source conditioning, or unequal thermal arcs. Its
positive diagonal constants and vanishing mixed entry therefore
do not establish a sign for the complete physical mixed pairing.

## 5. Fine factorization, response, and contacts

The exact fine factorization in
[exact_fine_pfaffian_elimination.md](../exact/exact_fine_pfaffian_elimination.md)
uses only center-invariant adjoint Wilson blocks. Its ordered pair
updates and Pfaffian prefactor are consequently center invariant.
Applying (4) before or after that finite exact fine integration gives
the same full source coefficient. The final coefficient is the
original bordered Pfaffian polynomial, including on singular
retained charts. No inverse of the retained operator is used here.

The original left link derivative commutes with the central change
of variables, since `exp(u T_a) z_e U_e = z_e exp(u T_a) U_e`.
Therefore every original-link derivative of a clover source retains
its exact center character, and every derivative of an adjoint
transport remains center invariant. This applies coefficientwise
to the complete even-source convention and its cubic contacts. A
source derivative cannot be replaced by differentiating the
Pfaffian alone.

For the mass response, the exact integral identity is still

\[
\partial_m\widehat\Phi=-\widehat{\Phi\Sigma},\qquad
\partial_m\langle\Phi\rangle
=-\langle\Phi\Sigma\rangle
 +\langle\Phi\rangle\langle\Sigma\rangle
\tag{22}
\]

when the insertion has no explicit mass dependence. Its explicit
derivative must otherwise be included. For a `beta`-independent
insertion the exact connected gauge response is

\[
\partial_\beta\langle\Phi\rangle
=\left\langle\Phi\sum_px_p\right\rangle
 -\langle\Phi\rangle\left\langle\sum_px_p\right\rangle.
\tag{23}
\]

For `B_0`, the explicit derivative of its `1/beta` cubic coefficient
is included in addition to (23). These statements follow by
differentiating the full finite integrals. The derivative of `Z_N`
and the derivatives of both factors of `(Z_N c_2)^2` remain present
when normalized numerator or determinant values are differentiated.
The finite sign sums do not remove any normalization contact.

## 6. What has and has not been integrated

The calculations actually performed are: the exact finite group
average (4)–(5); the full-family coefficient cancellations (9) and
(11); the exact remaining-integral reduction (10); the nonzero local
color tensor (18); and all four-spinor local row matrices (20).
The accompanying exact checker also enumerates the `2^12` center
assignments on the complete six-face cube to verify the group algebra.
That cube is an algebraic check of (5), not an original finite-period
Ward calculation.

The full Pfaffian-weighted coefficient left by (10) has not been
evaluated. No estimate of the remaining gauge series is shown small
relative to the complete original `c_2` and determinant at
`beta_N=4 log N`. A coefficient at `beta=0`, even if subsequently
evaluated, would need such a same-signal remainder bound before
giving physical endpoint evidence on this trajectory.

In particular, this file supplies neither opposite signed
`P` endpoints with determinant exclusion on their possible-zero set,
nor a sequence of admissible masses for which

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{24}
\]

It therefore supplies no new completion credit under the unchanged
mass-tuning criterion. Direct Ward, the ledger, and the acceptance
criteria are unchanged.

The independently replayable calculation is
[verify_exact_center_sign_and_local_haar.py](verify_exact_center_sign_and_local_haar.py),
with frozen output
[exact_center_sign_and_local_haar_certificate.json](exact_center_sign_and_local_haar_certificate.json).
The output reports exact rational arithmetic and local method scope;
it does not report a full `N=36` quadrature or an asymptotic result.
