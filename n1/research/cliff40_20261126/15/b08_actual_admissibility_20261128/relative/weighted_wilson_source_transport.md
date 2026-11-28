# Complete Wilson-convolution weights for the original gauge multipliers

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/relative_supplier_4045`. Task `cliff40-15`,
Issue 149, original Wilson–Majorana B08.3. Immutable input
`f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c`, tree
`7d5642d4f53426088881047563419bd075415484`.

During this work PR 166 advanced independently to
`05ee770eb6127df1cf5a768a85c020b702102ccd`, tree
`ffbe61a4367612a602df753567a207897b51c82c`. Its two complete
kinetic/current notes [8,9] were read before delivery. They already
prove the same Bessel tail used below and the joint Casimir values of
the conjugated link. These are attributed as concurrent prior results,
not counted again as new theorems. The added actual logarithmic
source-moment comparison in section 6 is distinct.

**Proved bounded result.** The actual Wilson convolution admits explicit
weighted half-conjugation estimates for an original fundamental link,
an original adjoint link, and every leaf of an original spatial clover.
All irreducible representations are retained. The estimates give an
exact sufficient gauge-energy moment in the same complete current norm
whose square is `N^3 Z_N c_2`; its unknown propagation factor cancels.
Finiteness of this moment at each cutoff is proved. Section 6 improves
this to an explicit relative bound with a squared logarithmic dependence
on the actual current norm. Its required cutoff-uniform rate, and the
complete Ward error comparison, are not proved. No endpoint sign, mass
trajectory, or credit is claimed.

The independently inherited local density estimate
`||F^(-1/2)(D_i^a F)F^(-1/2)|| <= 12/(1+m)` is already stronger than
the author's initial finite-rank estimate. It is inherited, not a new
result of this packet. It does not bound the source moment below.

## 1. Actual convolution and its complete coefficient ratios

The original transfer uses the unchanged product convolution `K` with
one-link weight [1]

\[
W(U)=e^{-\beta}\exp\!\left(\frac\beta2\operatorname{tr}_{\mathbf2}U\right),
\qquad \beta=\frac4{g^2}>0.
\tag{1}
\]

The index `n` is the existing nonnegative highest-weight index of [1]:
the corresponding irreducible representation has dimension `n+1`.
The exact eigenvalue formula and its recurrence were already proved in
the input kinetic-character supplier [6]; they are inherited here.
The modified Bessel function in the next display is specified by its
entire convergent series. Thus no asymptotic formula is used:

\[
I_n(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{2k+n}}{k!(k+n)!},\qquad
\frac{a_n}{n+1}=
\frac{2e^{-\beta}}\beta I_{n+1}(\beta)>0.
\tag{2}
\]

Indeed the normalized class Haar integral, with eigenvalues
`exp(\pm i theta)`, is

\[
\begin{aligned}
a_n
&=\frac{2e^{-\beta}}\pi\int_0^\pi
e^{\beta\cos\theta}\sin\theta\sin[(n+1)\theta]\,d\theta\\
&=e^{-\beta}\bigl[I_n(\beta)-I_{n+2}(\beta)\bigr]
=\frac{2(n+1)e^{-\beta}}\beta I_{n+1}(\beta).
\end{aligned}
\tag{3}
\]

For every integer `n>=0`, the series gives the exact recurrence used
in (3). The integral representation, obtained by expanding the
exponential and evaluating each beta integral, gives

\[
I_{n+1}(\beta)=
\frac{(\beta/2)^{n+1}}{\sqrt\pi\,\Gamma(n+3/2)}
\int_{-1}^{1}e^{\beta x}(1-x^2)^{n+1/2}\,dx.
\tag{4}
\]

Here `Gamma` is the Euler gamma function, so its occurrence in (4)
is a number, not the exterior-power operator `Gamma` in the fermion
source theorem. Differentiating (4) and the series (2) yields

\[
0<\frac{I_{n+2}(\beta)}{I_{n+1}(\beta)}
=\frac{\int_{-1}^{1}x e^{\beta x}(1-x^2)^{n+1/2}\,dx}
{\int_{-1}^{1}e^{\beta x}(1-x^2)^{n+1/2}\,dx}<1.
\tag{5}
\]

The numerator is positive after pairing `x` and `-x`; the strict
upper bound follows from `x<1` on the integration interval. Hence

\[
1<\frac{I_{n+1}(\beta)}{I_{n+2}(\beta)}
=\frac{2(n+2)}\beta+\frac{I_{n+3}(\beta)}{I_{n+2}(\beta)}
<1+\frac{2(n+2)}\beta.
\tag{6}
\]

For `n>=1` the inverse adjacent ratio also satisfies

\[
\left(1+\frac{2(n+1)}\beta\right)^{-1}
<\frac{I_{n+1}(\beta)}{I_n(\beta)}<1.
\tag{7}
\]

These inequalities hold at every positive beta and every
representation. They use the Wilson kernel itself, not a replacement
heat kernel.

## 2. Operator domains and the sharp unitary-multiplier step

The original `X_(e,a)` is the Haar-skew-adjoint derivative for the
link change `U_e -> exp(s T_a) U_e`, with
`T_a=-i sigma_a/2` [2]. On all functions of that link,

\[
-\sum_{a=1}^{3}X_{e,a}^2
\quad\hbox{has eigenvalue}\quad\frac{n(n+2)}4,
\qquad
\sqrt{1-4\sum_{a=1}^{3}X_{e,a}^2}\quad\hbox{has eigenvalue}\quad n+1.
\tag{8}
\]

The square root and inverse weights below are the positive
self-adjoint functions of this complete Haar Laplacian. They commute
on different links. The complete finite Peter–Weyl polynomials form a
common dense domain for the initial calculation. Extending a bound
from that domain never removes a representation.

The original matrix `U_e` acts by unitary multiplication on
square-integrable functions with their full two-dimensional fundamental
matrix index. The other links and every original Fock occupation are
spectators. Multiplication by `U_e` couples representation `n` to
`n+1` and, when `n>=1`, to `n-1`. Both couplings are retained.

The same complete coupled Casimir eigenvalues are also calculated
in the concurrent exact temporal-clover note [9, section 6]. The
half-power and difference estimates below are their weighted
consequences. There is no triangle-inequality multiplicity loss. To
see this,
use the right angular generators for this single calculation; their
quadratic sum is precisely (8). Conjugation by multiplication by
`U_e` adds the fixed fundamental generators to them. The resulting
quadratic sum commutes with the original quadratic sum, because the
original quadratic sum commutes with every right generator. Their
complete joint angular-momentum decomposition has the two values just
listed. Therefore the squared singular values of the half-conjugated
unitary, on an incoming representation `n`, are exactly

\[
\frac{I_{n+1}(\beta)}{I_{n+2}(\beta)},\qquad
\frac{I_{n+1}(\beta)}{I_n(\beta)}\quad(n\ge1).
\tag{9}
\]

For the opposite half-conjugation they are the reciprocals. For inverse
link multiplication the same argument uses the left angular generators.
This is a full unitary identity on the original link space, including
all degeneracies. It is not a physical Hilbert-space restriction.

More explicitly, conjugating each positive convolution power by the
unitary multiplier gives the same function of the conjugated Casimir.
Since the two Casimirs strongly commute, the half-conjugated multiplier
is the original unitary multiplier times the positive square root of
their joint eigenvalue ratio. The difference from the unitary
multiplier is the same unitary times that positive square root minus
one. These identities hold first on the dense polynomial domain. The
displayed inverse weights then give bounded extensions; the unbounded
half-conjugations are used only on the resulting weighted domains.

Using (6)–(9), for either sign of the two half powers, one obtains
the bounded extension

\[
\boxed{\left\|
K^{\mp1/2}U_e^{\pm1}K^{\pm1/2}
\left[1+\frac2\beta\left(
\sqrt{1-4\sum_{a=1}^{3}X_{e,a}^2}+1\right)\right]^{-1/2}
\right\|\le1.}
\tag{10}
\]

In (10) the orientation of the link may be chosen independently of
the conjugation signs. All other one-link convolution factors cancel
exactly, so `K` is the full original product operator.

The stronger difference estimate follows from the same commuting
positive ratio operator. For `x>=0`,

\[
\sqrt{1+x}-1=\frac{x}{\sqrt{1+x}+1}\le\frac{x}{2},\qquad
1-\frac1{\sqrt{1+x}}\le\sqrt{1+x}-1.
\tag{11}
\]

Consequently

\[
\boxed{\left\|
\left(K^{\mp1/2}U_e^{\pm1}K^{\pm1/2}-U_e^{\pm1}\right)
\left(\sqrt{1-4\sum_{a=1}^{3}X_{e,a}^2}+1\right)^{-1}
\right\|\le\frac1\beta.}
\tag{12}
\]

For the original adjoint transport, the identical complete coupling
calculation has shifts by `-2,0,2` whenever the corresponding
representation is allowed. The exact recurrence product gives

\[
\boxed{\begin{aligned}
\Bigg\|&K^{\mp1/2}\operatorname{Ad}(U_e^{\pm1})K^{\pm1/2}\\
&\times\left\{
\left[1+\frac2\beta\left(
\sqrt{1-4\sum_{a=1}^{3}X_{e,a}^2}+1\right)\right]
\left[1+\frac2\beta\left(
\sqrt{1-4\sum_{a=1}^{3}X_{e,a}^2}+2\right)\right]
\right\}^{-1/2}\Bigg\|\le1.
\end{aligned}}
\tag{13}
\]

Neither (10) nor (13) asserts bounded half-conjugation without its
displayed weight. The entire induced representation tail stays in the
right-hand operator domain.

## 3. Every original spatial clover leaf is included

Each original spatial plaquette at `N>=36` uses four distinct links.
Its four fundamental matrix factors remain in their original order.
When (10) is applied successively, the weight for one link commutes
with all the other link factors. Thus

\[
\boxed{\left\|
K^{\mp1/2}U_p^{\pm1}K^{\pm1/2}
\prod_{e\in p}\left[1+\frac2\beta\left(
\sqrt{1-4\sum_{a=1}^{3}X_{e,a}^2}+1\right)\right]^{-1/2}
\right\|\le1.}
\tag{14}
\]

For one original spatial clover based at `x`, the union of its four
leaves contains twelve distinct spatial links. Applying (14) to its
eight oriented terms and retaining their coefficient `1/8` proves

\[
\boxed{\left\|
K^{\mp1/2}F_{ij}(x)K^{\pm1/2}
\prod_{e\in\bigcup_{p\in\mathrm{clover}_{ij}(x)}p}
\left[1+\frac2\beta\left(
\sqrt{1-4\sum_{a=1}^{3}X_{e,a}^2}+1\right)\right]^{-1/2}
\right\|\le1.}
\tag{15}
\]

Here `i,j` are original spatial directions. Unused inverse weights for
a particular leaf are contractions and commute with that leaf. The
ordinary matrix norm of each link product is exactly one. No leaf,
color coefficient or physical spinor output is removed. A temporal
clover is still its original complete two-step angular-derivative
mark; (15) does not replace it by a spatial multiplication operator.

## 4. Exact application to the actual current norm

For this section and section 6 choose the actual kinetic-centered
presentation [7],

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2}.
\tag{15a}
\]

Every marked column is changed by the **same exact unitary**
as the transfer. The unitary is the polar factor of
`K^(1/2)(v F_m^can)^(1/2)`, explicitly the closure of

\[
K^{1/2}(vF_m^{\rm can})^{1/2}
\left[(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2}\right]^{-1/2}.
\tag{15b}
\]

The original convolution is injective with dense range, and the
positive multiplication is boundedly invertible at each fixed allowed
parameter. Thus this polar factor is unitary on the complete physical
space. It conjugates the original canonically normalized transfer to
(15a). Conjugating every complete marked source and every transfer
power by (15b) leaves all physical traces and source norms unchanged.
The entire electric, magnetic and cubic content stays inside the
transformed marks. No mass or coupling derivative is taken here; a
future differentiated representation must differentiate this unitary
too.

In this presentation retain the complete marked columns `T_(chi_a)`
and both thermal arcs from [3]. Their exact padding identity is

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2>0.
\tag{16}
\]

The Hilbert–Schmidt norm in this formula is on the complete physical
space. For the fundamental matrix inequality (12), tensor each entire
column in (16) with the identity matrix `I_2`. Its squared norm is
exactly twice the original squared norm. The two-dimensional factor
only carries the existing gauge-matrix multiplier; it adds no physical
fermion and changes no physical law.

Applying (12) to every column gives the actual source-normalized bound

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left(K^{-1/2}U_eK^{1/2}-U_e\right)
\left[T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\quad\le\frac1{\beta^2}
\frac{\displaystyle\sum_a
\left\|\left(\sqrt{1-4\sum_{b=1}^{3}X_{e,b}^2}+1\right)
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}.
\end{aligned}}
\tag{17}
\]

The index `a` in (16)–(17) is the original complete output spinor
index. The index `b` in the gauge derivative is the original color
generator index. The square sum of gauge derivatives preserves the
physical space. In the numerator on the first line only, the output
may have an open fundamental gauge index; its norm is the norm in the
full original gauge-function space. Its input is every physical state.
This does not assert that an isolated colored insertion is a physical
observable.

The Casimir in (17) is the bare link Casimir in the kinetic-centered
presentation just specified. It is not asserted to have the same
one-sided moment as the untransformed Casimir in the potential-centered
presentation. Likewise the bare link multiplier in this auxiliary
coefficient estimate is not automatically the unitary transform of
an original composite insertion.

Both sides keep the interacting propagation, the physical partition,
every Majorana occupation, and the actual current. Therefore no
bare-reference lower bound and no unexplained exponential denominator
is present in (17).

At every fixed allowed `N,m,beta`, the moment on the right is finite.
Indeed (2) gives faster-than-polynomial decay of every one-link
convolution eigenvalue. Every power of the complete Haar Laplacian
times `K^(1/2)` is Hilbert–Schmidt at fixed finite spatial volume.
The middle multiplication in (15a) is bounded at each such fixed point.
Thus one ordinary transfer has all the finite derivative bounds needed
here. The complete transformed marked current is bounded, by the
original marked-kernel bound and unitarity [1,4]. Finally `(t-4)/2>=4`
at all original periods, including odd periods; factoring off one
ordinary transfer justifies the same assertion for the possible
fractional remaining power. This proves finiteness, without a finite
representation cutoff.

On the prescribed single running family, substitution is exact:

\[
\beta_N=\frac{4\log N}{K_0},\qquad
\frac1{\beta_N^2}=\frac{K_0^2}{16(\log N)^2}.
\tag{18}
\]

Thus a sufficient **unproved** actual moment supplier for the left
side of (17) to tend to zero is

\[
\lim_{\substack{N\to\infty\\3\mid N}}
\frac{\displaystyle\sum_a
\left\|\left(\sqrt{1-4\sum_{b=1}^{3}X_{e,b}^2}+1\right)
T^{(N/3-4)/2}(TT_{\chi_a}T)T^{(2N/3-4)/2}\right\|_2^2}
{(\log N)^2N^3Z_Nc_2(N/3)}=0.
\tag{19}
\]

Equation (19) must hold on the actual masses and the same fixed
positive `K_0` being used. It is not established at small `K_0`, and
it is not established at `K_0=1`.

## 5. Exact remaining scope

The complete required error source is the four-step `T_(Phi_a)` of
[3], containing the product, Bianchi and force defects, the Wilson
term, the full cubic term and every source/normalization derivative.
Equation (17) supplies one genuine Wilson-specific constituent
estimate. It does not identify that complete error with a single
fundamental multiplier difference. Such an identification would need
the entire ordered source map and all its coefficient derivatives.

The accepted relative Cauchy estimate still requires

\[
\frac{\displaystyle\sum_a
\|T^{(t-4)/2}T_{\Phi_a}T^{(N-t-4)/2}\|_2^2}
{N^3Z_Nc_2(t)}\le\frac1{1024}
\tag{20}
\]

with the additional original derivative normalization where specified.
Neither the inherited local density derivative bound nor an unmarked
plaquette tail implies (19) or (20). A positive insertion at an
arbitrary time is not a positive source event, as [3] proves. No such
insertion is used here. Commuting the gauge derivative through the
whole transfer word only controls a commutator; it does not control
the one-sided gauge-energy norm in (19), because the derivative
commutes with the complete convolution itself. A closing estimate
therefore needs actual source-state information, not only the local
unmarked relative density derivative.

The results (10)–(17) are actual Wilson weighted bounds, replacing an
invalid hard representation-bandwidth claim by an explicit complete
weight. They leave the complete signed endpoint and admissible-root
conditions open. The accepted score remains `2021/50=40.42`.

## 6. A proved logarithmic bound for the complete kinetic source moment

This extension uses the complete actual source columns in (16), not
an arbitrary-time insertion interpreted as a positive event. It was
proposed by the coordinating author `/root` and derived here. Its only
noncommutative comparison is an operator fractional-power inequality
whose domain is stated explicitly below.

First, the series in (2) gives, term by term,

\[
0<\frac{I_{n+1}(\beta)}{I_1(\beta)}
\le \min\left\{1,\frac{(\beta/2)^n}{(n+1)!}\right\}.
\tag{21}
\]

For `n>=1`, `n! >= (n/e)^n`. This follows by summing `log k` and
bounding the sum below by its integral. Since `e<3`, equation (21)
gives `I_(n+1)/I_1 <= 2^(-n)` whenever `n>=3 beta`. For every
`0<epsilon<=1`,

\[
\begin{aligned}
&\sup_{n\ge0}(n+2)
\left(\frac{I_{n+1}(\beta)}{I_1(\beta)}\right)^{\epsilon/2}\\
&\quad\le3\beta+2+\frac{2}{e\epsilon\log2}.
\end{aligned}
\tag{22}
\]

On `n<3 beta`, use `n+2<=3 beta+2`. On its complement use
`(n+2) exp[-epsilon n log(2)/2]`; its `n` term is at most
`2/(e epsilon log 2)` and its constant term is at most two. Every
other link contributes a convolution eigenvalue no larger than one.
Therefore (22) proves the full-space operator bound

\[
\left\|
\left(\sqrt{1-4\sum_{b=1}^{3}X_{e,b}^2}+1\right)
K^{\epsilon/2}\right\|
\le3\beta+2+\frac{2}{e\epsilon\log2}.
\tag{23}
\]

A sharper estimate improves the dependence on beta. The coordinating
author `/root` independently rederived it during this turn; before
delivery the identical final tail and the same ratio monotonicity were
found in the concurrent note [8, section 1], to which they are now
attributed. The ratio `I_(n+1)/I_n` is the
expectation of `x` in the integral (4) with index decreased by one.
Pairing `x` and `-x` makes it the expectation of
`x tanh(beta x)` on `0<x<1` with the normalized density

\[
\frac{\cosh(\beta x)(1-x^2)^{n-1/2}}
{\displaystyle\int_0^1\cosh(\beta y)(1-y^2)^{n-1/2}\,dy}\,dx.
\]

Increasing `n` multiplies the unnormalized density by `1-x^2`.
Equivalently its normalized expectation is reweighted by that
factor and divided by its complete expectation. The first function
is strictly increasing and the reweighting factor strictly decreasing.
The double-integral covariance formula has strictly negative integrand
off the diagonal, so

\[
\frac{I_{n+2}(\beta)}{I_{n+1}(\beta)}
<\frac{I_{n+1}(\beta)}{I_n(\beta)}
\qquad(n\ge0).
\tag{23a}
\]

Combining this with the recurrence at `n>=1` gives

\[
\begin{aligned}
\frac{I_{n-1}}{I_n}
&=\frac{2n}{\beta}+\frac{I_{n+1}}{I_n},\\
\left(\frac{I_{n+1}}{I_n}\right)^2+
\frac{2n}{\beta}\frac{I_{n+1}}{I_n}&<1,\\
\frac{I_{n+1}}{I_n}
&<\sqrt{1+\frac{n^2}{\beta^2}}-\frac n\beta
=\exp\!\left[-\operatorname{arsinh}\frac n\beta\right].
\end{aligned}
\tag{23b}
\]

Here `arsinh` denotes the real inverse hyperbolic sine. Its integral
formula gives `arsinh x >= log(1+x) >= x/(1+x)` for `x>=0`.
Multiplication of all the ratios in (23b), retaining every index, gives

\[
\frac{I_{n+1}(\beta)}{I_1(\beta)}
\le\exp\!\left[-\sum_{j=1}^n
\operatorname{arsinh}\frac j\beta\right]
\le\exp\!\left[-\frac{n(n+1)}{2(\beta+n)}\right].
\tag{23c}
\]

For `n<=beta` the half-power of this last bound is at most
`exp[-epsilon n^2/(8 beta)]`. For `n>=beta` it is at most
`exp[-epsilon n/8]`. The maximum of `n exp[-epsilon n^2/(8 beta)]`
on nonnegative real `n` is exactly `2 sqrt[beta/(e epsilon)]`;
the maximum of `n exp[-epsilon n/8]` is exactly
`8/(e epsilon)`. The extra constant two in `n+2` contributes at
most two. This proves the sharper complete operator estimate

\[
\boxed{\left\|
\left(\sqrt{1-4\sum_{b=1}^{3}X_{e,b}^2}+1\right)
K^{\epsilon/2}\right\|
\le2+\max\left\{
2\sqrt{\frac{\beta}{e\epsilon}},\frac8{e\epsilon}
\right\}.}
\tag{23d}
\]

No representation is terminated in this argument. The split at
`n=beta` is only a proof of a supremum bound over the whole set.

The complete canonical density from [7] has `6N^3` complex modes,
`||A_can||<=3`, and `1+m<=B_m<=m+7`. Its two exterior pairing
factors each have norm at most `exp(9N^3)`: the quadratic
annihilation generator has norm at most one half of the sum of the
singular values of `A_can`, hence at most `9N^3`. The complete middle
factor has eigenvalues equal to products of unoccupied one-particle
eigenvalues, so its norm is at most `(m+7)^(6N^3)` throughout the
original cap. All occupations are included. Since `0<v<=1`,

\[
0<T\le e^{18N^3}(m+7)^{6N^3}K,
\qquad \|K\|\le1.
\tag{24}
\]

For `0<epsilon<=1`, monotonicity of the positive fractional power
gives `T^epsilon <= [e^3(m+7)]^(6N^3 epsilon) K^epsilon`.
For clarity, this fractional-power monotonicity follows by integrating
the resolvent inequality in the positive integral representation
of `x^epsilon`; it does not assert order for integer powers greater
than one. The associated range-factorization inequality is

\[
\left\|K^{-\epsilon/2}T^{\epsilon/2}\right\|
\le [e^3(m+7)]^{3N^3\epsilon}.
\tag{25}
\]

Equation (25) means the unique bounded extension obtained from
`T^epsilon<=constant K^epsilon`. It supplies exactly the range
inclusion needed for the negative power of `K`. Thus no unbounded
inverse is applied outside its domain.

Apply (23d) and (25) to the left end of each **entire** column in
(16). The remaining power of `T` is `(t-4-epsilon)/2`, which is
positive for every original period. Hilbert–Schmidt Hölder in the
complete spectral measure of `T`, summed over all four source
outputs, gives

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|T^{(t-4-\epsilon)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\quad\le
\left[
\frac{\displaystyle\sum_a
\left\|(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\right]^{\epsilon/(t-4)}.
\end{aligned}
\tag{26}
\]

To verify (26), regard the squared norms as the positive sum of
`lambda^(2s)` times the full squared column matrix elements, for
`0<=s<=(t-4)/2`. Hölder proves logarithmic convexity between its
two endpoints. No commutation of a marked current with `T` occurs.
All eigenvalues are positive, whether smaller or larger than one.

Combining the three inequalities yields the explicit actual bound

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left(\sqrt{1-4\sum_{b=1}^{3}X_{e,b}^2}+1\right)
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad\le
\left(2+\max\left\{
2\sqrt{\frac{\beta}{e\epsilon}},\frac8{e\epsilon}
\right\}\right)^2\\
&\qquad\times
\exp\!\left\{\epsilon\left[
6N^3(3+\log(m+7))+
\frac1{t-4}\log
\frac{\displaystyle\sum_a
\left\|(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\right]\right\}.
\end{aligned}
\tag{27}
\]

The bracket multiplying `epsilon` is nonnegative. Indeed (24)
implies `||T|| <= [e^3(m+7)]^(6N^3)`, and applying this to the
removed left power bounds the denominator of the logarithm by its
numerator times `[e^3(m+7)]^(6N^3(t-4))`. This also handles a
logarithm that is individually negative. No assumption that the
unrescaled transfer is a contraction is made.

Choose `epsilon` to be the reciprocal of one plus that entire
nonnegative bracket. It lies in `(0,1]`, and the final exponential
factor in (27) is at most `e`. Finally use
`(2+x)^2<=8+2x^2` for `x>=0` and bound the maximum of the two
positive squares by their sum. The fully expanded resulting bound is

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left(\sqrt{1-4\sum_{b=1}^{3}X_{e,b}^2}+1\right)
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad\le8e+8\beta\Bigg[1+6N^3(3+\log(m+7))
+\frac1{t-4}\log
\frac{\displaystyle\sum_a
\left\|(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\Bigg]\\
&\qquad+\frac{128}{e}\Bigg[1+6N^3(3+\log(m+7))
+\frac1{t-4}\log
\frac{\displaystyle\sum_a
\left\|(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\Bigg]^2.
\end{aligned}}
\tag{28}
\]

Everything in (28) is the actual complete source, transfer and
normalization in the declared kinetic-centered presentation. It is a
proved relative moment bound with logarithmic signal loss, not merely
pointwise finiteness. An exponentially small actual signal therefore
enters through its logarithm in this bound. No quantitative lower rate
for that signal is inferred.

The explicit `N^3` term in (28), and the uncontrolled logarithmic
ratio, prevent this result from establishing the vanishing rate (19).
It also supplies no comparison between an original rough-field event
and this positive source moment. A further Wilson-specific estimate
must control that ratio and all complete error-source terms on the
same actual law. The same warning applies to a proposed combination
with an unmarked rare-plaquette probability.

## Sources and verification scope

1. `sources/source_transfer_theorem.md`: actual Wilson convolution,
   complete fermionic source map, physical trace and source bounds.
2. `sources/current_and_ward.md`: generators, original clovers, every
   physical field and the full Ward defect.
3. `sources/actual_source_relative_boundary.md`: actual full-source
   norm, exact padding, and inherited invalid-inference boundaries.
4. `sources/physical_current_discrete_wronskian.md`: complete marked
   current and coherent adjoint, original physical normalization.
5. `sources/constructive_haar_ward_attempt.md`: inherited local
   canonical-density derivative and its actual marked-source boundary.
6. `sources/physical_wilson_kinetic_characters.md`: inherited exact
   Wilson eigenvalues, recurrences, physical kinetic witnesses and
   prior adjacent-ratio bounds.
7. `sources/thermal_response.md`: exact canonical density and
   kinetic-centered transfer normalization.
8. `sources/concurrent_complete_wilson_link_commutator.md`:
   concurrent full Wilson ratio monotonicity, Gaussian/linear tail,
   link commutator and thermal displacement bounds at `05ee770`.
9. `sources/concurrent_complete_temporal_clover_commutator.md`:
   concurrent exact full temporal mark, joint conjugated-Casimir
   eigenvalues, complete ordered remainder and its surviving
   coefficient derivatives at `05ee770`.

`source_registry.json` records byte-exact copies, the input-tree Git
blob identities, SHA-256 digests and immutable URLs. The mathematical
proof above addresses every original representation and every positive
beta. Finite checks evaluate the coefficient recurrences, complete
tensor-product multiplicities, the weight inequalities, exact twelve-
link clovers, and both thermal padding exponents. They do not evaluate
an original compact gauge integral or prove (19) or (20).

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/relative_supplier_4045`.
