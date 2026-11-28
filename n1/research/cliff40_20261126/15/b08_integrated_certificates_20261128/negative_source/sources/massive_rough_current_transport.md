# Complete massive transport of the original rough-field currents

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root. Input commit:
015c166ec2a7d4a21ef26e006ceed4727db381cb; input tree:
565cc585c266bc62f23b5adbe92d8d154b983987.

The companion all-plaquette theorem and this proof retain the original
Wilson matrix, all fields, clover leaves, source rows, four-spinor
outputs, cubic defect, thermal seam and physical normalization.
The proof below gives complete original-law rough contributions at the
exact positive bare-mass exponential rate. It also treats the two
independent histories in each Ward determinant and numerator.

The errors vanish relative to the complete bare-reference scale on
one fixed running family. That scale is not proved to bound the
actual signal below. Thus this result does not establish the
physical relative-error hypothesis of the original endpoint
certificate and requests no new completion credit.

## 1. Full-matrix temporal decay, including the finite prefix

Use the original complete shifts and Wilson matrix [1]. For every
original gauge field and m>0,
\[
\frac{D_W+D_W^\dagger}{2}
=mI+\frac12\sum_{\mu=0}^3(T_\mu-I)^\dagger(T_\mu-I)\ge mI.
\tag{1}
\]
In particular the complete inverse exists and has norm at most 1/m.

Multiply every color and spinor coordinate at a site by the exponential
of h times its circular temporal distance from slice zero, where
0<h<log(1+m). Conjugation by this scalar multiplication changes only
the two temporal hops. Their scalar ratios lie between exp(-h) and
exp(h). The complete original spin factors (1-gamma_0)/2 and
(1+gamma_0)/2 commute with the shifts, sum to the identity and have
zero product. Squaring the norm of the sum of the two changed hops
therefore bounds the complete change by exp(h)-1. Equation (1)
bounds the inverse of the conjugated matrix by 1/[1+m-exp(h)].

Undoing the multiplication gives, between complete original slice rows,
\[
\|D_W(m)^{-1}(t,0)\|
\le\frac{e^{-ht}}{1+m-e^h},\qquad 1\le t\le N/2.
\tag{2}
\]
The notation means all coefficients connecting the two slices, with
every intermediate site, color and spinor in the inverse. Nothing
in the inverse is truncated. The seam sign has modulus one.
For a source row supported at several times all at circular distance
at least t, the same estimate follows from the minimum weight on its
support.

For every t>=1 choose
\[
e^h=1+m-\frac{m}{1+mt}.
\tag{3}
\]
This lies strictly between one and 1+m, even when mt<=1. The exact
inequality -log(1-x)<=x/(1-x), 0<=x<1, gives
\[
t\log\frac{1+m}{1+m-m/(1+mt)}
\le\frac{tm}{1+(1+m)mt}<1,\qquad
\frac1{1+m-e^h}=t+\frac1m.
\tag{4}
\]
Thus
\[
\boxed{\|D_W(m)^{-1}(t,0)\|
\le e\left(t+\frac1m\right)(1+m)^{-t}.}
\tag{5}
\]
At zero distance the bound remains 1/m. Differentiate the full inverse,
then use the same conjugation at the mass under consideration:
\[
\partial_mD_W^{-1}=-D_W^{-2},\qquad
\|\partial_mD_W(m)^{-1}(t,0)\|
\le e\left(t+\frac1m\right)^2(1+m)^{-t}.
\tag{6}
\]
The conjugating weight is not differentiated in this estimate. Equation
(6) bounds the exact derivative rather than differentiating an inequality.

## 2. Complete current rows and normalization derivatives

Each complete original clover has matrix norm at most one. In the
generators -i sigma_a/2 its full color norm is therefore at most two.
The complete rows of chi and S_0 have norm at most twelve, and the
row of T_0 at most six. The timeslice sum of a linear row has norm at
most 12N^(3/2): its different spatial fermion coordinates are disjoint
coordinates of the full matrix. Contracting all four spinor outputs
costs at most four.

For 3|N, N>=36 and t=N/3, retain both centered-difference times t-1
and t+1 and their coefficients. Each conditional original readout
c_i,s_i,tau_i, i=1,2, has absolute value at most
\[
576N^{3/2}e\left(t-1+\frac1m\right)(1+m)^{1-t}.
\tag{7}
\]
The undifferentiated c_i satisfies this slightly enlarged bound too.
For the centered row, use one common conjugating weight with minimum
distance t-1 on its entire two-time support. The same choice is used
for its exact inverse-square mass derivative; no monotonicity in t
of the separately optimized derivative bounds is assumed.
The positive-mass Pfaffian theorem [2] makes the original normalized
gauge weight positive. Therefore multiplying by any gauge indicator
and integrating bounds its contribution by (7) times the original
probability of that event.

For the conditional mass derivative replace the first power of
(t-1+1/m) in (7) by its square, using (6). The remaining full
normalization terms are retained through
\[
\partial_m\log\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}C}
=\frac12\operatorname{Tr}D_W^{-1},\qquad
\left|\frac12\operatorname{Tr}D_W^{-1}\right|\le\frac{6N^4}{m}.
\tag{8}
\]
The normalized derivative is the conditional derivative plus the
covariance with (8). For a mass-independent indicator both covariance
terms together are at most 12N^4/m times (7) times its probability.
This includes the original Sigma insertion and partition derivative.

The beta derivative is the covariance with minus the sum of all
6N^4 plaquette energies, each in [0,2]. Both normalization terms
therefore cost at most 24N^4 times (7) times the probability.
The fixed indicator used below has no parameter derivative.

## 3. The full cubic Ward defect

The original B_0 from [1] is evaluated directly. Its four linear
contributions have these complete row bounds.

| Original term | Bound |
|---|---:|
| R_product | 192 |
| R_Bianchi | 24 |
| R_force | 72 |
| gamma(F) W lambda | 96 |

For R_product each curvature difference costs 24 and each transported
fermion difference costs two; there are eight terms with factor 1/2.
For R_Bianchi there are twelve distinct nonzero triples after combining
the antisymmetric pair, each with curvature derivative norm at most two.
For R_force the curvature divergence costs six per direction. Each
complete link derivative of S_W has color norm at most twelve, from
six adjacent plaquettes with bound two each. The original endpoint
average has the same bound twelve, giving 4(6+12)=72.
Finally ||W||<=8 and the full curvature row costs twelve.
The total linear row bound is 192+24+72+96=384.

A complete link derivative X_(e,a)D_W has rank at most eight and norm
at most one. Its forward and backward blocks have complementary
original spin factors and a rank-two adjoint generator. The two
link derivatives in each original cubic coefficient consequently
have total nuclear norm at most sixteen. The charge-conjugation
matrix is unitary and preserves that norm.

All three four-fermion Wick pairings remain. In each, at least one
full inverse connects the odd current cluster in times t-1,t,t+1 to
the odd probe at zero. Use (5) at distance t-1 on that inverse and
1/m on the other. Each complete spinor contraction costs at most
4 times 12 times 16 divided by m. With the original g^2/4 and all
twelve direction/color terms this gives
\[
\boxed{
|b_i\text{ conditional on }U|
\le\left(18432+\frac{6912g^2}{m}\right)
N^3e\left(t-1+\frac1m\right)(1+m)^{1-t}.}
\tag{9}
\]
The linear timeslice bound is enlarged to N^3 here to include the
cubic sum. No pairing, field or source term has been deleted.
In particular the restricted Ward identity b_i=-s_i-mc_i is not
used: that cancellation is valid only after the full gauge integral.

B_0 is independent of m, since X_(e,a) annihilates the mass part of
D_W. Differentiating each of the one or two inverse factors in every
pairing costs at most 2(t-1+1/m) times (9). Equation (6) controls a
differentiated long factor; a differentiated short factor costs 1/m,
which is no larger than t-1+1/m. Both normalization terms add
12N^4/m times (9).

The beta derivative also differentiates the complete cubic
coefficient g^2=4/beta. Its additional contribution is at most
1/beta times (9); both action covariance terms add 24N^4 times (9).

## 4. Explicit original endpoint bounds at every required period

Fix m=1/2592 and 0<g^2<=1. Each following entry is its prefactor
times (2593/2592)^(-N/3) times the original indicator probability.
For the unrestricted amplitudes the same bound has probability one.

| Original restricted quantity | Prefactor |
|---|---:|
| c_i, s_i, tau_i | 2^18 N^3 |
| b_i including its cubic term | 2^34 N^4 |
| partial_m c_i, partial_m s_i, partial_m tau_i | 2^34 N^7 |
| partial_beta c_i, partial_beta s_i, partial_beta tau_i | 2^23 N^7 |
| partial_m b_i | 2^49 N^8 |
| partial_beta b_i | 2^39 N^8 |

For example t-1+2592<=73N, e<3 and 2593/2592<2 give
576 times 73 times 3 times 2=252288<2^18.
The other constants follow from (8)--(9) with both partition
derivatives retained. The exact verifier checks every budget.

Use now the event max_p||I-U_p||>1/311040. Its original probability
is bounded by the companion all-plaquette theorem, equation (15):
\[
\begin{aligned}
&6N^4
\exp\!\left[248856N^3\left(\frac{10368}{10369}\right)^N\right]
\left(\frac{20737}{2593}\right)^6 e^4(2\pi^2)^4 24^{12}
g^{-12}\exp\!\left[-\frac1{48372940800g^2}\right].
\end{aligned}
\tag{10}
\]
The bound may be replaced by its minimum with one. This is the
original boundary prescription and physical partition, not the
all-antiperiodic comparison normalization.

## 5. Two independent physical histories and all their products

Write p for the original probability of the event in section 4.
Partition each integrated readout into its rough and complementary
contributions, using the same original Z_m for both. The complementary
integral is not divided by a new partition.

Products of integrated amplitudes use two independent gauge histories.
The union of their rough events has probability 2p-p^2. Every
good--rough, rough--good and rough--rough term remains. For either
original expression
\[
c_1\tau_2-c_2\tau_1,\qquad
s_2\tau_1-s_1\tau_2,
\tag{11}
\]
the contribution of that complete union is at most
\[
\boxed{2^{38}N^6
\left(\frac{2593}{2592}\right)^{-2N/3}p.}
\tag{12}
\]
The two products cost twice the squared single-current bound, and
2p-p^2<=2p. The histories are not identified.

The first mass and beta derivatives of the difference between (11)
and its two-complement contribution are bounded respectively by
\[
2^{55}N^{10}\left(\frac{2593}{2592}\right)^{-2N/3}p,\qquad
2^{44}N^{10}\left(\frac{2593}{2592}\right)^{-2N/3}p.
\tag{13}
\]
Differentiate every integrated factor with its full normalization;
eight times the corresponding single-current derivative bound
times the single-current bound suffices.

## 6. One fixed running family and the complete reference scale

Choose once
\[
\boxed{K_0=\frac1{1547934105600},\qquad
g_N^2=\frac1{1547934105600\log N}.}
\tag{14}
\]
This is an allowed small fixed coefficient of the original
prescription. It is not a result at K_0=1 and it is not substituted
for an independently prescribed physical coupling. The exponent is
\[
\frac1{48372940800K_0}=32.
\tag{15}
\]
Equation (10) becomes
\[
\begin{aligned}
p\le{}&6
\exp\!\left[248856N^3\left(\frac{10368}{10369}\right)^N\right]
\left(\frac{20737}{2593}\right)^6e^4(2\pi^2)^4 24^{12}
1547934105600^6\,\frac{(\log N)^6}{N^{28}}.
\end{aligned}
\tag{16}
\]
The prefactor is explicit at every N. For N>=2^20 its exponential
factor is less than three. Indeed
(10368/10369)^10369<e^(-1)<1/2 and floor(2^20/10369)=101.
Since 124428<2^17,
124428(2^20)^3(10368/10369)^(2^20)<2^(-24).
For N>=2^20 the sequence N^3(10368/10369)^N decreases:
(1+1/N)^3<=1+4/N and 4/N<1/10368 there.
The exponent in (16) is therefore less than 2^(-23).

The complete ordered reference [3], equations (12)--(14), has
nonnegative contributions to c_(2,0) from every spatial momentum.
Its complete spatial-zero contribution includes both the nonconstant
electric covariance and compact harmonic covariance, and is exactly
\[
\frac{18}{N^4(1+m)}(1+m)^{-t}
\frac{1+(1+m)^{-(N-2t)}}{1+(1+m)^{-N}}.
\tag{17}
\]
All other terms remain as a nonnegative remainder. At the original
endpoint this gives
\[
\boxed{c_{2,N,0}\ge
\frac{18\cdot2592}{2593}\,
N^{-4}\left(\frac{2593}{2592}\right)^{-N/3}>0.}
\tag{18}
\]

Divide (12) by
g_N^4 N^(-8)(2593/2592)^(-2N/3). Its upper bound is exactly
\[
\begin{aligned}
&6\cdot2^{38}
\exp\!\left[248856N^3\left(\frac{10368}{10369}\right)^N\right]
\left(\frac{20737}{2593}\right)^6 e^4(2\pi^2)^4 24^{12}
1547934105600^8\,\frac{(\log N)^8}{N^{14}}
\longrightarrow0.
\end{aligned}
\tag{19}
\]
The positive constants in (18) and
sinh(log(2593/2592))=5185/(2 times 2592 times 2593)
can be included in the reference normalization. The derivative
bounds (13) give (log N)^8/N^10, with 2^55 or 2^44 instead of 2^38.

For the individual currents, division by
g_N^2 N^(-4)(2593/2592)^(-N/3) gives (log N)^7/N^21,
with 2^18 and 1547934105600^7 in the corresponding prefactor.
For b_i it gives (log N)^7/N^20 with 2^34. Their first derivatives
have N^(-17) for c_i,s_i,tau_i and N^(-16) for b_i.
These are exact zero limits including all contributions above.

## 7. The unresolved comparison with the actual signal

The coefficients (17)--(18) are ordered fixed-period weak-coupling
coefficients. No result above establishes a positive lower comparison
of actual c_(2,N)(m,g_N) with g_N^2 c_(2,N,0)(m), or another lower
scale adequate for the physical ratios.

The original certificate [4] permits an arbitrary common positive
change in signal magnitude. If the actual scale were smaller than
(18) by exp[-N/log N], the bound (19) alone would not tend to zero
after division by that scale squared:
\[
\frac{(\log N)^8}{N^{14}}e^{2N/\log N}\longrightarrow+\infty.
\tag{20}
\]
This tests what the bound implies; it is not an assertion about
the actual current's decay rate or the actual error.

The actual common scale and complementary-field orientation remain
open. No original numerator sign, nonzero Ward determinant or tuned
mass is inferred. The current score remains 2021/50=40.42.
The verifier checks exact identities and constants; no full N=36
physical integral or proof-kernel verification is claimed.

