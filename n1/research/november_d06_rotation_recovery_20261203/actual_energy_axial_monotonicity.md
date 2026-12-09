# Actual microscopic energy: axial monotonicity, averaged low momentum flattening and full covariance convergence

D06 Issue #300 / PR #303, Wilson–Majorana, operator Renko6626, native
Dot root. Parent 2286956a15a144cd5ce5f389c6e08ebf2136f033, frozen
criterion 496b64b7c802cf87e13431a8b22630ea45a352a2.
Use R92 actual_action_pressure_channel.md blob
a78db3930d00255b0919f27177d4a6ac2633613a §§1–2, original signed all-AP
and R78 positive compressed restoration, R89 axial_transfer_dyadic_decay.md
§§2–4, R94 fixed-offset Maxwell law far_candidate.md
690f98573a880ecdf6849b63c49adbe3049f7804 and sharp pressure average
actual_maxwell_pressure_average.md 2d2d4f8799f3f1e0fd51f151406eca3aa6a8b3fa.
All quantities use the actual same source and normalization on the
R92 compatible compact interior (lambda,u) rectangle and calendars.
Use R95 quantitative energy supplier in actual_quantitative_maxwell.md:
let delta_N tend to zero with uniform error in beta times mean energy
and beta² times connected energy covariance at every separation.
The conclusions below hold for any such verified delta_N; they use
the quantitative supplier only at its stated scope, and do not
assume any physical scalar q correlation estimate.

## 1. Exact monotonicity on each axis for the original closed unit cell source

Use the actual e_square from R92: 1/4 of the 24 elementary faces of the
closed unit four-cell. It has one step in each time-axis choice, and
is a reflection-even bounded marked-step coefficient. Subtract the
original signed mean before forming the operator. For a transverse
momentum p use the real cosine and sine profiles with the normalization
N^(-3/2), and corresponding selfadjoint marked operators B_cos,B_sin.
As R92 §1, a closed unit mark is in the one-step kernel, not a product
of two half marks; the t=0 two-mark contact is the actual joint kernel.
For 1<=t<=N-1 the partial transverse covariance c_t(p) is
```
 Z^-1 sum_(i,j) b_ij lambda_i^(N-t-1) lambda_j^(t-1),
 b_ij=|(B_cos)_ji|²+|(B_sin)_ji|²=b_ji>=0.
```
The original physical transfer T is positive compact trace class and
Z=Tr T^N>0; no physical gap nor a positive spacetime Pfaffian is used.
This formula is exactly R92 using the two real profiles; at k=0 use
the correct cosine norm, sine zero. Isolate terms lambda_i>=lambda_j,
lambda_i>0, paired weights b_ij, and split half weight on the equal
eigenvalue (including i=j) diagonal. Both-zero terms vanish since N>2.
This gives a positive finite measure nu on [0,1] with
```
  c_t(p)=int (v^(t-1)+v^(N-t-1)) d nu(v).
```
Use 0^0=1. The remaining contact c_0(p) is independent of the axial
frequency; it need not be positive separately.

For discrete k=2pi r/N and 0<=v<1 the complete real sum in t of one
forward component is
```
 R(k,v)=Re [e^(ik)(1-v^(N-1)e^(-ik))/(1-v e^(ik))]
       = [(1+v^N) cos k - v - v^(N-1)]/[1-2v cos k+v²].
```
The reversed component gives the same real sum, including k=0.
As a function of c=cos k its derivative is
```
 (1-v²)(1-v^N)/(1-2vc+v²)² >=0.
```
For v=1 the original sum is N-1 at k=0 and -1 elsewhere, hence also
nondecreasing in c. This proves that the original signed e_square
Fourier covariance is coordinatewise nonincreasing in shortest
|k_i|, with any other three momenta held fixed, in each of the four
actual transfer directions. This is stronger than its maximum being at
zero. The full signed trace can be used even when the signed history
functional is not pointwise positive. Exact positivity concerns only
the weights of the separated two-step terms.

Use the R92 actual symmetric site stencil e_s, whose multiplier
s(k)=prod_i cos²(k_i/2) satisfies 0<=s<=1 and is also coordinatewise
nonincreasing. Its spectrum equals s times e_square's. The actual
positive compressed covariance differs from signed by sp, uniformly
on the full grid (bounded gauge mark comparison, including V price).
Since the original signed e_square spectrum is >=-sp by this
comparison, at fixed other coordinates decreasing s preserves the
monotonic ordering up to sp. Iterate four directions; for
```
 S_N(k)=beta² hat Cov_mu(e_s,e_s)(k),   M_N=max_k S_N(k)
```
we have M_N=S_N(0)+sp, and S_N(k)>=S_N(p)-sp whenever every
shortest |k_i|<=|p_i|. No assumption of monotonicity of the mass mark q.

## 2. Exact compact positive frequency average and the low momentum deficit

Let chi be a fixed nonnegative smooth bump supported in [-1,1]^4,
nonzero, and chi_B(x)=chi(x/B) on the lattice torus (N>>B>>1).
Set on the full frequency grid
```
 W_B(k)= |sum_x chi_B(x) e^(-ikx)|² / (V sum_x chi_B(x)²).
```
Then W_B>=0 and sum_k W_B=1 exactly by finite Parseval. Its Fourier
coefficient (characteristic sum over the grid) is
w_B(h)=sum_x chi_B(x)chi_B(x+h)/sum chi_B².
In shortest coordinates w_B=0 outside |h|_infty<=2B,
0<=w_B<=1, and
```
 1-w_B(h)=(1/2)||tau_h chi_B-chi_B||²/||chi_B||²
        <= C min(1, |h|²/B²).
```
Indeed for |h|<=B, use the Lipschitz bound on the bump and count its
two compact support translates; larger shifts use the trivial bound.
For all |k_i|<=c_0/B with c_0 small enough, the real part of the
Fourier bump is at least c sum chi_B(x), hence W_B>=c B^4/V.
There is a fixed positive total W_B mass in the box
[c_0/(2B),c_0/B]^4, uniformly for N/B sufficiently large.
Call this box Q_B.

The R94 infinite limiting e_s covariance K(h) is nonnegative and
absolutely summable, |K(h)|<=C(1+|h|)^-8, its sum is 9/2 and
sum |h|² K(h)<infinity. R95 uniform covariance comparison gives
```
 |A_N(B)-9/2| <= C (delta_N B^4 + B^-2),
 A_N(B)=sum_k W_B(k) S_N(k) = sum_h w_B(h) beta² Cov_mu(e_s0,e_sh).
```
The last equality uses the actual finite discrete transform.
For the limit kernel identify the shortest chart for |h|<=2B;
none of its nontrivial tails reaches a torus wrap in this compact
average. The omitted infinite tail is included in the bound
sum (1-w_B) K<=C/B². The error constant is uniform over the parameter
rectangle. This estimates a true finite observable, not just its
pointwise limiting Fourier transform.

R94's original signed pressure argument on the fixed-u slice gives
```
 int_[lambda1,lambda2] M_N d lambda
       = (9/2)(lambda2-lambda1) + O(delta_N)+sp.
```
For the rate, f_N=-logN p_beta=(beta omega e_s)/lambda has
uniform error O(delta_N) to 9/(2lambda); integrate by parts with
lambda² at fixed u,m=−u/logN in the original partition exactly as
in R94, then transfer the zero mode and use the maximum estimate.
Since M_N>=A_N, the integrated nonnegative deficit
int(M_N-A_N) is O(delta_N B^4+B^-2+delta_N).
Choose B=ceil(delta_N^(-1/6)), N>>B, so it is O(delta_N^(1/3)).
Also M_N>=9/2-C delta_N^(1/3) pointwise. Comparing this lower bound
with the integrated pressure yields
```
 int |M_N-9/2| d lambda <= C delta_N^(1/3).
```
For any grid k with every |k_i|<=c_0/(2B), monotonicity in (1)
implies S_N(k)>=S_N(p)-sp for every p in Q_B (thus the direction
for deficit is M-S_N(k)<=M-S_N(p)+sp).
The positive fixed mass of Q_B gives, uniformly in each lambda,u,
```
 sup_[all |k_i|<=c_0/(2B)] (M_N-S_N(k))
      <= C (M_N-A_N(B))+sp.
```
Consequently
```
 int sup_[all |k_i|<=c_0/(2B)] |S_N(k)-9/2| d lambda
     <= C delta_N^(1/3).                             (L)
```
All integrals are uniform at fixed u in the same R92 compact
rectangle. This is stronger than equality of two averaged zero
modes: the actual Fourier spectrum flattens near zero and its
maximum converges in parameter L1. It is NOT unaveraged uniform
convergence at a prescribed coupling. No limit interchange with
the full physical source has been assumed.

In particular, for the engineering-dimension-two centered energy
mark beta e_s and smooth fixed physical compact tests f,g on a
guarded physical torus, the normalized lambda-averaged covariance of a² sum f(ax)
beta (e_s(x)-mean) approaches (9/2) int f g. For clarity take fixed
physical torus P=Na. The Fourier formula is
```
 Var/cross = a^4 sum_k S_N(k) conj(fhat_std(k)) ghat_std(k),
 fhat_std=V^(-1/2) sum_x e^(-ikx) f(ax).
```
For modes with bounded physical momenta k/a, use (L); in fact
the low-momentum box radius c/B is much larger than a. The outside
modes are negligible, by smooth physical test Fourier summation
by parts (or the weighted discrete gradient identity:
a^4 sum_(|k_i|>c/B) |fhat_std|² <=C (aB)²
a^4 sum_x |D_a f|²). The same bound for g and Cauchy, combined
with int M_N<=C, pays all high modes. Parseval gives convergence
to the Riemann integral (the unnormalized lambda integral also has the factor lambda2-lambda1). Thus this covariance alone is white
noise contact at its dimension-two normalization on these
parameter averages, not a jointly Gaussian macroscopic law.
For fixed compact chart in the admitted joint calendar the same
discrete gradient and Riemann bounds apply, or keep only the
fixed-torus assertion. The physical mass-source dimension-three
normalization in D06 instead has the extra a^-2 cost; (L) does
not pay that cost for its action compensator or for q.

## 3. Strong microscopic full lattice covariance control

R89's axial positive spectral ratio formula and derivative proof
(2)–(7) applies to the actual e_s one: its complete read and slab
length are fixed O(1), and it is reflection-even (R92 stencil).
For example enclose its finite read in a fixed odd site slab,
then use the original signed midpoint transfer and restore to
mu_r. Replace R89's Lambda bound by S_N's own scaled M_N+sp.
For each fixed difference multiindex alpha, the resulting
actual bound is uniform:
```
 |Delta^alpha [beta² Cov_mu(e_s0,e_sh)]|
     <= C_alpha M_N prod_i (1+d_i(h))^(-1-alpha_i)+sp.
```
No factor polynomial in beta from the read range. Let K_N(h)
be K evaluated at a centered shortest representative (on even
boundary ties choose either sign; scalar symmetry makes K equivalent).
The actual uniform comparator bounds |D(h)|<=delta_N for
D=beta² Cov_mu-K_N; the product decay bound and K decay bound
give |D(h)|<=C(1+M_N) prod (1+d_i)^-1+sp.
For the K term this follows from K<=C(1+d_infty)^-8 and
prod(1+d_i)<=C(1+d_infty)^4. The sp can be absorbed in delta_N
or treated via V polynomial costs.

There are at most C 2^s(s+1)^3 lattice points in product dyadic
bins with integer s=sum_i floor(log2(1+d_i)). Indeed each bin
contains at most C 2^s points and the number of quadruples of
nonnegative integer scales summing to s is binomial(s+3,3).
For A=C(1+M_N), split s at log2(A/delta_N). Direct geometric
summation of min(delta_N²,A²2^-2s) times this count gives
```
 sum_h |D(h)|² <= C A delta_N (1+log(A/delta_N))³+sp.
```
At every bounded-M_N selection it is O(delta_N log³(1/delta_N)).
No unjustified second moment in parameter M_N: take square roots
and integrate using int M_N<=C; sqrt(A) log^(3/2)(A)<=C A for
A>=1, so
```
 int ||D||_(ell² of torus) d lambda
       <= C sqrt(delta_N) (1+log(1/delta_N))^(3/2).
```
Terms wrapping near the representative boundary do not affect
this undifferentiated comparison and use just bounded actual
periodic distance. This is full microscopic bare covariance l²
convergence, not a weighted a^-6 physical shell or full q.
The actual scalar far residual, tuned mass and common D10
hierarchy remain open. No route, G, acceptance or score change.

## 4. A separately paid exact Maxwell addback, not an estimate of its residual

Periodize the actual fixed-offset limiting kernel by
K_per(h)=sum_(z in Z^4) K(h+Nz). This is an absolutely convergent
periodization of the positive scalar covariance kernel of the free
Maxwell energy, hence its discrete Fourier values are nonnegative
(the absolutely summable Fourier series sampled on the grid).
It differs from K_N by O(N^-8) uniformly, since all nonprincipal
translates have distance >=c N times a summable translate norm.
Use the exact deterministic decomposition
beta² Cov_mu(e_s0,e_sh)=K_per(h)+D_per(h), with D_per not assumed
positive. The R95 uniform and l² bounds are unchanged by this
additional O(N^-8) error. For the guarded R61 angular test whose
jets through degree three vanish, |psi_bar(ah)|<=C min(1,(a d)^4)
in the centered chart. Summing K_per by four-dimensional shells
(the periodized remainder costs at most a^-2 V O(N^-8), also o(1)
on both calendars) yields
```
 |a^-2 sum_h K_per(h) psi_bar(ah)| <= C a²(1+log(1/a)) + o(1).
```
Indeed the shells up to a^-1 cost a² sum_(1<=d<=a^-1) d^-1,
and beyond it cost a^-2 sum_(d>a^-1) d^-5=O(a²). For the actual
flat compensator Y=alpha (e_s-mean) the same addback is multiplied
by (alpha/beta)², bounded throughout the strict strip. This is a
genuine paid covariance *reference*, not a physical subspace of q,
not a claim that D_per is positive, and not any a^6 bound on the
uncontrolled actual-minus-limit kernel.
