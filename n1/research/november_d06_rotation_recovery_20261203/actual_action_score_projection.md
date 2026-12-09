# Actual finite-range Haar score subtraction and a paid complete action-score projection

D06 Issue #300 / PR #303, task november-d06-rotation-recovery-20261203,
human operator Renko6626. Original Wilson–Majorana, input
761f6f87a74ded415d480d4c0870606ce7372f6e; frozen D06 acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2.
Native Dot root and native Astra r93_score independent derivation,
separately attributed mathematical review and actual finite tests. No Codex.
We construct an explicit finite-range subtraction on the true positive
compressed gauge-history representative. It retains the exact source
covariance after adding its paid contact component; a nonzero spectral
floor in the gauge-action part need not represent any nonlocal
obstruction. On every strict-strip history parameter, the ENTIRE
orthogonal projection onto translates of the actual action score has
negligible angular contribution. Further the whole six-elementary-
plaquette score roster has a uniformly elliptic covariance Gram,
so its *larger* projected covariance has an exponentially short-range
pointwise bound, not merely a diluted sparse-pivot portion. We neither use a physical-Hamiltonian gap nor establish the
orthogonal complement's physical correlation estimate.

## 1. Same actual positive law; a centered derivative score, not a physical clock

Use R78 compressed_gibbs_heatbath.md,
blob 69cec95f49d52927e6a12e564e7cd27e2de68d43,
actual positive density mu_r proportional to exp(-beta E+F_r) on the
complete product of compact SU(2) link groups, with d~beta³ log beta
and complete local read radius R=O(r), r~beta² log beta.
Use the original signed all-AP strict subpole common gap/bad comass,
PR53@548321c0d44bf166c895ad11d69bf25978425a54,
critical_mass_subpole_signed_chessboard.md,
blob f2f17d338387bba7ef075c905fcffe116fae9151, (1)-(5).
All bounded marks preserve the original source and signed normalization
by R78, with superpoly errors per fixed-polynomial N price. There
is no physical mass tuning. This includes the fixed physical torus
P=Na and the admitted joint calendar of R78. In this note sp means
smaller than every fixed inverse power of N (and a on these calendars).

Keep e=e_s, the actual site-centered plaquette-energy mark of R92
[actual_action_pressure_channel.md](actual_action_pressure_channel.md)
blob a78db3930d00255b0919f27177d4a6ac2633613a:
average the 16 adjacent unit-four-cell centered e_square marks
(the latter is 1/4 sum of 24 elementary faces). Thus sum_x e_x=E,
e_x has fixed finite read, hypercubic scalar symmetry, and no
determinantal derivatives. Let q=q_r be the complete original
compressed mass mark. Set alpha=8c_r, the actual flat-source
curvature-matching coefficient of R91; by the strict negative strip
m between -b2/beta and -b1/beta, |alpha| comparable to beta.
Write the real centered pair O=(q-E_mu q, Y) with
Y=alpha(e-E_mu e). The letter E_mu denotes expectation and
is distinguished from the Wilson action E.

The auxiliary Haar diffusion generator is
```
L A=Delta A + <grad(-beta E+F_r),grad A>.
F_x=L e_x .
```
The metric is the product bi-invariant metric with orthonormal
fundamental generators -i sigma_a/2, as in R92
[actual_action_pressure_floor.md](actual_action_pressure_floor.md)
blob 9d077dea4289be49fcca78e4c6698649c8f50e8a, (9)-(15).
On the finite compact group, log density smooth bounded polynomial
jets, L is symmetric by integration by parts:
```
E_mu L A=0,   <A,L B>_mu = -E_mu <grad A,grad B>.          (1)
```
The inner products are sesquilinear for complex smears, conjugate
the first factor. F is a genuine local smooth centered gauge mark
(read radius O(R), since e fixed and F_r finite range).
It is not a normalized Fock insertion or the logarithm of a positive
physical transfer eigenvalue.

For any centered stationary real scalar marks A,B let
C_AB(h)=E_mu[A_(x+h) B_x] (translation invariance),
hat C_AB(k)=sum_h C_AB(h) exp(-i k dot h), no volume
factor, k=2pi n/N. Equivalently use Ahat_k=V^-1/2 sum_x
exp(-i k dot x) A_x, Bhat_k similarly; hat C_AB=E[Ahat_k
conjugate(Bhat_k)], so the joint matrix of all marks is Hermitian
PSD at each k. Stationarity implies orthogonality of distinct
modes. The joint pair O transforms as two scalar marks under
the proper hypercube, via this metric and law. Consequently
all covariance components of these scalars, including score
components below, are invariant under the proper hypercube;
in particular -I makes the real kernels even. We may use a
proper-hypercube averaged relative test whose jets through cubic
vanish, as in R61. We keep complex notation to avoid a hidden
assumption about the Fourier phase or orientation.

## 2. Actual band of score covariance and exact finite support

Write
```
G(k)=hat C_FF(k) >=0,
D_e(k)=-hat C_eF(k)=E_mu ||grad ehat_k||² >=0,
B(k)=hat C_OF(k) (two-vector).
```
Here ehat_k may be centered; its derivative is unchanged.
Equation (1) gives:
- C_eF(h) is the expectation of minus the overlap of gradients of
  two fixed-read e marks. Hence it has fixed bounded-distance support.
- C_qF(h) is the analogous gradient overlap of q_(x+h) with e_x:
  zero when their complete link reads are disjoint, so support O(R).
  B_Y=-alpha D_e exactly.
- C_FF(h) equals -E_mu <grad F_(x+h),grad e_x> by (1)
  (use complex versions if needed). The complete reads of F and e
  have range O(R) and fixed, respectively. Thus this kernel also has
  support O(R), exactly, although the actual gauge law itself has
  no proven mixing. These are consequences of source differentiation
  and stationarity, not of a correlation bound for arbitrary local
  observables.

The R92 integrated weighted Bochner estimate for every A=sum_p w_p
I_p with deterministic |w_p|<=1 gives E_mu |L A|²<=C V,
without assuming deterministic conditional Hessian bounds (the
same actual random gradient was used there). Apply it to the real
cosine and sine parts of the plane-wave profile of e. The weights
are convex averages of the profile at nearby sites, sum to the
energy coefficient 1 for a constant profile, and each is bounded
by 1. Dividing by V and adding yields
```
0<=G(k)<=C_0                                          (2)
```
uniform in ALL Fourier modes and strict rectangle parameters.
Also D_e(k)<=C/beta by R84 fixed plaquette moments and finite
local overlap (gradient of each profile costs O(V/beta) in L²).
For |k|<=k_* with fixed small k_*>0, the lower gradient
estimate in R92 (compare cos(k·x) with its nearby plaquette
weights, squared error O(|k|² V/beta), baseline >=c V/beta
by (9)) gives
```
D_e(k)>=c_0/beta .                                   (3)
```
No normalization mistake at the zero mode: the normalized
cos(0) profile has squared norm one instead of 1/2; sine zero.
For nonzero small k the cosine part alone suffices for (3).
These are actual variational finite-dimensional score prices.

By Gram matrix positivity of (Ohat_k,Fhat_k),
```
B(k)B(k)^* <= G(k) C(k),   C(k)=hat C_OO(k).             (4)
```
If G=0 then B=0 by Cauchy; no division there. In particular
for a fixed deterministic C>=C_0, K_1^(minor)(k)=B B*/C
and C-K_1^(minor) are PSD. This minorant is a deterministic
covariance kernel decomposition (not necessarily independent
random fields). Its support is O(R), since each B component
has compact support. Its YY diagonal is alpha² D_e²/C>=c on
the whole small lattice momentum ball, at EVERY strict
parameter. Thus the uniform floor of R92 has a true finite-range
PSD supplier on the same measure, without diluting through
sparse pivot masks. This does not assert all YY fluctuations
are contact or that the original canonical fermion transfer
spectrum has such a subband. The qq diagonal may be much smaller.
For the single-step minorant K_1^(minor), and equally for each K_J below,
the diagonal at zero separation of its qq kernel is at most the actual
Var(q_x)=epsilon_beta²=O(beta^-1(1+log beta)²) at every
strict parameter (R92, not only selection). Its YY zero-separation
variance is at least c since the fixed small-momentum ball contains
a fixed positive fraction of Fourier modes, and at most C by the
R84 local second moment for beta e. Cauchy on the PSD kernel
gives |(K_J)_qY(0)|<=C epsilon_beta. Thus within this entirely
compact covariance component the flat-compensated R=q-Y satisfies
(K_J)_RY(0)<=-c+O(epsilon_beta), and
(K_J)_RR(0)-(K_J)_qq(0)>=c-O(epsilon_beta). This explains how
the R92 single-site nonorthogonality can be carried by a finite-range
positive covariance block; it does not imply an estimate of the
remainder or a sign at each individual momentum.
We now strengthen the construction to actual local subtracted marks.

## 3. Polynomial local regression, exact covariance payment

Choose a constant C>=C_0, and for integer J>=1 put
```
p_J(s)=(1/C) sum_(j=0)^(J-1) (1-s/C)^j,
p_J(0)=J/C,
s p_J(s)=1-(1-s/C)^J,  0<=s<=C,
A_J(k)=p_J(G(k)) B(k).
```
Our actual two-component local mark O^J is specified by
```
Ohat^J_k=Ohat_k - A_J(k) Fhat_k .
```
This is a deterministic, real convolution coefficient in position
space because the kernels are real (conjugate Fourier symmetry)
and p_J is a real polynomial. Its coefficients use the same
finite-volume mu data at each parameter. It is an auxiliary
decomposition of the original mark: we never replace the physical
mass or action by O^J without its covariance addback. The support
of the convolution coefficient A_J is O(JR), since G is finite
range and B finite range. Hence O^J is a complete gauge-only
local mark of radius O(JR) on the original histories. It is
smooth. At the original finite lattice, all fields and all
coefficients bounded by fixed polynomial prices for polylog J:
e, q, F bounded polynomials in beta (R78 finite-read derivative
bounds); covariance coefficients of B/G finite polybeta in
support; crucially for A_J use |p_J|<=J/C on the grid and
||B||_infty<=sqrt(G max diag C) by (4).
Even without common mass selection the pointwise fieldwise q/Y
sup and volume give at most polynomial N price for C, so all
Fourier coefficients of A_J bounded by sup on the grid.
Its finite support polylog then bounds the actual mark polynomial
in N, sufficient for R78 bounded-observable restoration.
No exponential product of coefficient l1 norms is assumed.

Exact calculation of the completed covariance gives
```
hat C_O^J O^J = C - K_J,
K_J=(2p_J-G p_J²) B B*
    =p_(2J)(G) B B*,
hat C_O^J F=(1-G/C)^J B .
```
Since p_(2J) increasing in J for this interval and
0<=s p_(2J)(s)<=1, (4) gives
```
0<=K_J<=K_(J+1)<=K_infty<=C,
K_infty(k)=B B*/G if G>0, 0 if G=0.                  (5)
```
All inequalities are matrix PSD and true pointwise at every
strict parameter. Both K_J and C-K_J are positive covariance
kernels. The support of K_J is O(JR), and K_J, as well as
O^J, is proper-hypercubic scalar in its entries/labels.
Since p_(2J)(s)>=1/C on the interval, the YY low-momentum
uniform floor persists in K_J. The mixed QQ,Y blocks are
retained exactly, not reinterpreted as independent.
In contrast to the raw flat subtraction (R92), this is an
actual variance-reducing **same-law** construction. The
infinite projection is the genuine L²(mu_r) orthogonal
projection onto the span of all lattice translates of F:
the normalized F Fourier smears are orthogonal by stationarity;
at each k of positive G the coefficient is B/G, and null modes
are absent. It follows that K_infty is their exact projected
covariance, not merely a lower bound from (4). Its spatial
range is not a priori finite. Equation (5) does NOT claim
that q orthogonal to score has small physical spectrum.

## 4. Pay the finite-range portion at original angular normalization

For q at a new common selected subpole mass or per-mass
average, R92 actual_rooted_green_comparison.md,
blob 55194eedbca562472f73a3b4018121023c26d23e supplies the
actual bound M_m=sup hat C_qq(k) with selected/averaged
M=O(beta^1/2(1+log beta)). At arbitrary mass write M_m,
do not silently substitute the selected bound.
In particular grid sup of (K_J)_qq is <=M_m by (5).
The complete H3 two-scalar angular price in R61/R78 is
a^-2 sum_h C_q(h) psi_bar(ah) plus previously paid
Wick, contact, anchor and superpoly errors.
The proper-hypercube averaged smooth relative test psi_bar
has compact support guarded in physical chart and all jets at
origin through order 3 vanish. Let the support radius (in
lattice units) of K_J be L_J=O(JR), 2L_J<N. Take the minimal
periodic representatives there. Extend its finite Fourier
sum to `H(theta)=sum_h (K_J)_qq(h) exp(-i theta·h)` for
real theta. Tensor trigonometric Bernstein bounds each
directional derivative by L_J ||H||_infty, and nearest mesh
in each of the four axes gives
||H||_infty <= M_m + C L_J/N ||H||_infty <= 2 M_m
for L_J/N sufficiently small. Iterating derivative estimates
gives all order-four derivatives <=C L_J^4 M_m.
Use continuous Fourier inversion of the guarded compact
physical test:
```
sum_h (K_J)_qq(h) psi_bar(ah)
   = (2pi)^-4 int psi_bar_hat(xi) H(-a xi) dxi.
```
Taylor-expand H at 0 through degree 3, along the segment
to -a xi. All polynomial terms integrate to zero because
test jets vanish; for remainder use C a^4 L_J^4 M_m |xi|^4
and the finite rapidly-decaying test Fourier moment.
Consequently
```
|a^-2 sum_h (K_J)_qq(h) psi_bar(ah)|
     <= C_psi a² L_J^4 M_m .                         (6)
```
For polylog J the price tends to zero at the common selected
mass or its normalized mass average (average of absolute
bounds). In fact at EVERY strict parameter, even without
this M_m selection, covariance dominance in (5) implies
(K_J)_qq(0)<=Var(q_x)=epsilon_beta² and
|(K_J)_qq(h)|<=epsilon_beta² by PSD.
The count of lattice representatives with support L_J is
O(L_J^4); the jets give |psi_bar(ah)|<=C a^4 L_J^4, hence
```
|a^-2 sum_h (K_J)_qq(h) psi_bar(ah)|
    <= C a² L_J^8 epsilon_beta²=o(1).                 (6a)
```
The same all-parameter argument for YY uses Var(Y_x)<=C
from R84 and its |alpha|=O(beta); mixed qY uses
C epsilon_beta. Thus all compact entries are paid for
polylog J, no selected mass or stiffness required.
At selected masses (6) is sharper than the prior compact-support
l1/Parseval bound O(a² L_J^6 M_m). It also prices all entries more sharply when the corresponding
Fourier bounds are polynomial in beta, e.g. on R92 common
pressure histories. Otherwise use (6a). This argument does not require
pointwise contact signs or reflection positivity of the
compressed positive law. All direct original signed source
contacts remain exactly as in R61. The compact PSD subtraction
can be restored on the original bounded gauge histories
with R78 sp error; the auxiliary score IBP itself was used
only under mu_r.

## 5. Complete score projection paid at every strict subpole parameter

The new independent score-variance lower bound
[actual_action_score_gap.md](actual_action_score_gap.md) proves
directly on mu_r
```
G(k)>=g_*>0  for |k|<=k_*                             (7)
```
uniform in every allowed strict parameter. It comes from the
positive Hessian-square term of integrated Bochner, a lower
bound on the actual gauge Hessian in *expectation with its
correlated gradient* and the improved expectation of the
fermion Hessian, not from a uniform all-field convexity.
Here `gap` only refers to the score covariance symbol in
this low-lattice-momentum band; it is NOT a spectral gap
of L or of the physical Hamiltonian. Globally G can vanish
(e.g. high momentum with zero centered-site averaging).
As a separate check, the older R92 joint pressure selection
would imply (7) there from D_e²<=G C_ee and C_ee<=C/beta²;
the new proof makes that selection unnecessary.

Choose J=ceil(beta²); for |k|<=k_* equation (5) gives
```
0<=K_infty-K_J = (1-G/C)^(2J) K_infty
           <= exp(-2 g_* J/C) C .
```
For either qq or YY and mixed, the full C symbol has at
most V times its corresponding single-site variance or
geometric mean (PSD and Fourier total mass). These are
polynomial N prices uniformly at every parameter, since
q variance <=epsilon_beta², Y variance <=C.
For high lattice momenta avoid any lower bound on G:
the error is PSD and <=C, so the same bound holds everywhere.
To physically test the high-mode error, write f_h=psi_bar(ah)
with guard and normalized discrete transform
fhat(k)=V^-1 sum_h f_h exp(-i k h). Poisson summation gives,
using compact smooth psi_bar on the physical chart (chosen
to wrap only at the empty guard),
```
fhat(k)=P^-4 sum_(ell in Z⁴) psi_bar_hat((k+2pi ell)/a).
```
In the centered Brillouin cube and |k|>k_* every term of the
alias sum has |(k+2pi ell)/a|>=k_*/a. Rapid Fourier decay
and a shell bound on the physical grid of spacing 2pi/P
give sum_|k|>k_* |fhat(k)|<=C_s a^(s-4) for arbitrary
s>4, and sum_all |fhat(k)|<=C. Bounds are uniform also for
the admitted joint P growth for smooth tests in a fixed chart,
with P bounded below. This is Fourier decay of a physical
smooth test, not smoothness of typical gauge fields.

Exact Fourier pairing with unnormalized covariance now gives
```
|a^-2 sum_h [(K_infty-K_J)_qq](h) f_h|
 <= C a^-2 V epsilon_beta² [exp(-c J)+ C_s a^(s-4)] = sp      (8)
```
by choosing s arbitrarily large on these logarithmic calendars
(V polynomial in a^-1), without a selected bound on M_m.
The same applies to YY and mixed entries (replace epsilon_beta²
by their variance or cross geometric mean). At selected masses
one may instead use their stronger Fourier sup bounds.
Together (6a),(8) prove that the **complete physical angular
defect of the entire action-score projected covariance**
vanishes at every strict subpole parameter, not just
at simultaneous energy- and mass-selected ones.
The exact full q covariance is the sum of this and the
covariance of the orthogonal complement; nothing is thrown
away from the original physical source. The local finite
mark O^J is enough for an equivalent angular problem with a
paid addback. Its low-mode cross covariance against F is
superpolynomially small, since (7) and the exact formula
from section 3 apply, with the same polynomial price.
Neither this nor (7) proves a physical transfer band estimate
or that a finite-range *exact* orthogonal complement exists
at high momentum. In particular the R92 nonzero action
plateau can be supplied by a compact PSD component of the
actual covariance; do not invoke it as a nonlocal obstruction
to physical rotation invariance.

## 6. Complete elementary-plaquette score space: true short range

The final, stronger part of the separate
[actual_action_score_gap.md](actual_action_score_gap.md) proof
establishes at every strict parameter a uniform matrix bound
for all six orientations mu<nu:
```
f_(lambda,x)=L I_(lambda)(x),
G_6(k)=hat C_ff(k),
g_6 I_6 <= G_6(k) <= C_6 I_6     (ALL k).              (9)
```
Here each mark is centered automatically by (1).
Its proof uses the mixed same-color Hessian of the two
distinct outgoing perpendicular links based at the lower
corner of each elementary plaquette. These share exactly
that one plaquette. Thus there is a Hessian-square lower
bound independent of the wave number or orientation
amplitudes, and no cancellation amongst the six fine
plaquette shapes. The Wilson and fermion Hessian terms
are controlled in the correlated-gradient integrated
Bochner identity. This is specific to the actual local
action and its six-plaquette family; replacing the measure
or the full log derivative is not involved.
Equation (9) is again a bound on a six-by-six **static score
covariance matrix**, not on the spectrum of the Markov
generator or the physical transfer.

Put B_6=hat C_Of, now a 2 by 6 matrix. By (1), every
entry of G_6(k) has Fourier coefficient support O(R):
E[L I_lambda(x) L I_eta(y)]
=-E <grad I_lambda(x),grad(L I_eta(y))>;
the first read is fixed and the second O(R).
Each cross B_6 likewise is exactly compact, since
E[O_x L I_lambda(y)]=-E<grad O_x,grad I_lambda(y)> and
q_r has finite read R. For an orientation flip or signed
coordinate permutation, the plaquette anchored x may
shift by a bounded lattice offset (reverse its orientation
if needed); the real trace removes inversion sign.
The entire translated six-roster thus transforms by a
permutation with corresponding Fourier unit-modulus
phases, a unitary change of score basis at each k.
The proper-hypercube scalar O covariance is unchanged;
all constructions below respect this equivariance.

Use p_J defined in section 3 with C>=C_6, now evaluated
on the Hermitian matrix G_6 by its polynomial (or finite
spectral theorem). The centered actual mark vector
```
Ohat^J_(6),k=Ohat_k-B_6(k) p_J(G_6(k)) fhat_k
```
has real finite convolution read O(JR), the same
polynomial boundedness arguments as section 3, and
```
hat C_O^J_(6) = C - K_(6,J),
K_(6,J)=B_6 p_(2J)(G_6) B_6^*,
hat C_O^J_(6),f=B_6 (I-G_6/C)^J .                    (10)
```
In a complex basis the order here matters: p_J(G_6)
commutes with G_6, not with B_6; calculate the cross
and quadratic terms before simplifying. Joint Gram
positivity gives 0<=B_6 G_6^-1 B_6^*<=C by eliminating
the invertible positive score block (complete the
square). This limiting covariance K_(6,infty) is
exactly the orthogonal projection onto the full span
of all lattice translates of all six plaquette
scores; different momenta are orthogonal, and (9)
makes the six-mode Gram invertible. Hence
```
0<=K_(6,J)<=K_(6,infty)<=C,
0<=K_(6,infty)-K_(6,J)<=exp(-cJ) C                  (11)
```
uniform in all lattice momenta and parameters,
not only low k. Equation (10) can be used with
J~beta², after which the full projection/cross errors
are superpoly in physical normalization. The score
span contains the translated e_s score from earlier
because e_s is a fixed linear convolution of the
elementary deficit marks and L is linear and commutes
with translations. We have proved removal of the
scalar e_s projection separately in section 5: note
that a PSD order between two projected covariances
would not alone prove a bound on their signed angular
defects.

**Pointwise screening with no volume factor.** The
inverse Fourier kernel of K_(6,J) has support radius
<=C_R(J+1) R, with fixed geometric constant C_R:
p_(2J)(G_6) is a polynomial of degree 2J-1 so each
convolution enlarges range by at most O(R).
For a periodic displacement h with shortest max
distance d(h) sufficiently larger than R, choose
J=floor(c_R d(h)/R) so that this radius is strictly
smaller than d(h). There is no hidden winding; support
in periodic distance obeys the triangle inequality.
K_(6,J)(h)=0. From (11) and the PSD two-entry
inequality, use normalized Fourier inversion:
```
|(K_(6,infty))_ij(h)|
 <= exp(-cJ) V^-1 sum_k sqrt(C_ii(k) C_jj(k))
 <= exp(-cJ) sqrt(Var(O_i(x)) Var(O_j(x))).
```
For d<=C R use the same last bound without exponential
from PSD of K_(6,infty) and enlarge the constant.
Thus uniformly on the finite actual lattice
```
|(K_(6,infty))_ij(h)|
 <= C exp(-c d(h)/R) sqrt(Var O_i Var O_j).           (12)
```
This is more than a frequency-test pairing: the
entire elementary-action score projected covariance
is genuinely short ranged in position space, with
no factor V or choice of energy pressure. In
particular, for i=j=q the prefactor is O(beta^-1
(1+log beta)^2) by R92, whereas Y variance is O(1).
For any fixed positive physical distance the
projected contributions (after any fixed polynomial
price in N or a^-1) are superpoly, since a R→0.
For the guarded arbitrary rotation price including
near points, use jets through order 3 of psi_bar:
```
|a^-2 sum_h (K_(6,infty))_ij(h) psi_bar(ah)|
 <= C a² sqrt(Var O_i Var O_j)
        sum_h d(h)^4 exp(-c d(h)/R)
 <= C a² R^8 sqrt(Var O_i Var O_j) = o(1).            (13)
```
Compact support of the guard selects a unique physical
lift. For d close to the torus cuts the exponential
already pays all fixed polynomial prices; alternatively
work with the minimal representatives and no support
there. On common selected masses the finite J version
also has the sharper tensor-Bernstein price (6), but
(12)-(13) require NO mass selection. This controls the
whole genuine score-projected block even in separated
correlations, not merely its near angular window.
No claim that the residual C-K_(6,infty) has a
physical spectral gap. It is a different, auxiliary
L² projection; positive transfer and source saturation
are restored by the unchanged R78/R61 source identities.

**Actual point-to-set reduction, not just unconditional covariance.**
Let Pi_6 O_x be the true L² projection onto the six-score
space and X_J,x its finite-convolution approximation with
multiplier B_6 p_J(G_6) fhat, rather than the complementary
mark in (10). For either component i=q,Y, the squared
L² error at a site has Fourier diagonal
```
[B_6 G_6^-1 (I-G_6/C)^(2J) B_6^*]_ii .
```
By the spectral theorem this is <=exp(-cJ) C_ii(k);
normalized Fourier summation gives
||Pi_6 O_i(x)-X_J,i(x)||_2<=C exp(-c'J) sqrt(Var O_i).
Fix an active fine-link ball B of radius b around x
(hold its complement), with b≫R. For every elementary
plaquette p all of whose links are active,
```
E_mu[L I_p | held links outside B]=0                 (14)
```
exactly. Indeed the derivatives of I_p only act on
these four active coordinates; conditional Haar
integration by parts with their actual conditional
density is the same as (1), holding the others fixed.
Alternatively pair with any smooth exterior test
(the derivative overlap is zero) and use density of
such tests. This does not require that L I_p's entire
read is interior: its drift may read exterior, which
is held during this integration. For J chosen as in
(12) with C_R(J+1)R+constant<b, every plaquette in
X_J,x has all four links active. Hence X_J,x has zero
conditional mean for the ACTUAL law, not a reference
block law. Conditional expectation is an L² contraction,
so
```
||E_mu[Pi_6 O_i(x)|outside B]||_2
     <= C exp(-c b/R) sqrt(Var O_i).                 (15)
```
In particular the original neutral scalar and its
full score-orthogonal complement have exterior
conditional means differing by at most this term.
The point-to-set problem from R88 thus genuinely
reduces to the same-law orthogonal complement at
mesoscopic and physical distances; no user-facing
source is changed. Conditional means of that
complement itself still have no sufficiently strong
uniform bound. This also works on irregular active
sets containing this ball by contraction, not any
held-exterior density comparison. No claim of
independence of the projected fields is used.

## 7. Open estimate

The true conditional-mean / action-score-orthogonal scalar
covariance at physical separation still must pay the R61
far shell price a² sum r⁴ B_N(r), or equivalent anisotropic
test estimate. No estimate follows just from orthogonality
to the elementary-plaquette score roster, nor does (7) prove mixing
in the physical Hilbert space. A next concrete target is
to find a larger true source-dependent family of local
Haar score directions whose low-mode projection exhausts
the neutral scalar covariance at physical precision (or a
genuine source-specific bound on the residual); no assumed
uniform Poincare/log-Sobolev or closure under integration.
Do not infer the tunable critical mass, D10 common graded
hierarchy, or full D06 from this restricted current result.
