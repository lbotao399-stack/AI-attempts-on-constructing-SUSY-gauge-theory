# Actual local Wilson mass carrier as positive kinetic density plus small scalar and divergence sectors

D06 Issue #300 / PR #303, task november-d06-rotation-recovery-20261203,
operator Renko6626, original Wilson–Majorana. Input
b5b294fc6074e01c5488944eef751e0d09d18145; D06 criterion remains
496b64b7c802cf87e13431a8b22630ea45a352a2.
Native Dot root and native Astra r92_source_split (exact split, magnetic
density estimate, and curvature commutator); separately attributed review.
No Codex. This is a weak-field **actual-measure** estimate of the
separate local components of the genuine scalar carrier, not a Taylor
expansion around one smooth configuration. In particular its negative
mass density is small even in L²; the kinetic energy and divergence
components have controlled L^p convergence for every fixed 1<=p<2.
These rates are logarithmic, not sufficient for the long, physically
normalized H3 covariance.

## 1. Exact positive spectral mark, same source and law

Take the usual N^4 lattice, beta=4 log(N)/K, a=P/N (or the admitted
joint calendar), m in [-b2/beta,-b1/beta], 0<b1<b2<b_pole strict.
Use original all-AP Wilson D=m+W+K_D, W=1/2 B^*B, K_D
anti-Hermitian gamma first difference. Here B acts on all positively
oriented links e=(x,y=x+mu), (Bv)_e=v_x-T_e v_y; T_e is the real
adjoint color transport (with the fermion sign at a seam), identity
on spin. The letter K_D is unrelated to calendar K. Thus
W=sum_mu(1-(T_mu+T_mu^*)/2),
K_D=sum_mu gamma_mu(T_mu-T_mu^*)/2 in shift notation, with
Hermitian Clifford matrices.
Use native PR53@548321c0d44bf166c895ad11d69bf25978425a54,
critical_mass_subpole_signed_chessboard.md blob
f2f17d338387bba7ef075c905fcffe116fae9151 Eq(1)-(5), original
orientation and normalizing denominator. On the good event Gamma,
s_min(D)>=c/beta, Pf positive; its complement has superpoly mass
under the actual positive compressed mu_r (R78, [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md),
blob 69cec95f49d52927e6a12e564e7cd27e2de68d43). The bounded-polynomial
moment comparisons to the complete translated/rotated positive lift
and original signed law are those of R78; no unlifted inverse on its
zeros.

Let Q=D^*D, let `C_D>||D||` with fixed margin and
d=ceil(beta^3 log beta). The intermediate scalar log polynomial L_d
is R78's uncompressed monotone approximation. Use its positive
spectral derivative
```
M=L'_d(Q)=C_D^-2 sum_{j=0}^{d-1}(I-Q/C_D²)^j
        =(1-(1-Q/C_D²)^d)/Q
```
with polynomial interpretation at zero, so 0<=M<=d/C_D² everywhere,
D M D^*<=I. This symbol is not the native rare-field comass.
At good fields M=Q^-1+O(exp(-c beta log beta)) in operator norm,
including fixed polynomial factors. Exact derivative of the
quarter log trace with respect to an independent additive onsite
mass is
```
q_(d,x)=(1/4) tr_x(D M+M D^*).
```
R78 Markov jet comparison gives q_d−q_r superpoly uniformly on all
fields (both bounded polynomials). In particular use q_d with the
same positive law mu_r, not with a new perturbed determinant.

Define real density rho_x=tr_x M>=0, oriented kinetic edge
b_e=tr(B M B^*)_ee>=0, and oriented current
j_e=Re tr(gamma_mu T_e M_yx). Let
Delta rho_x=sum_(y neighbor x)(rho_y−rho_x), and
div j_x=sum_mu(j_(x,x+mu)−j_(x−mu,x)).
The local exact identity is
```
q_(d,x)=(m/2) rho_x+(1/8)sum_(e incident x)b_e
                  −(1/8)Delta rho_x+(1/4)div j_x.        (1)
```
Indeed q=(1/4)tr_x({m+W,M}+[K_D,M]).
For e=(x,y), b_e=rho_x+rho_y−2 Re tr(T_e M_yx).
The anticommutator is
tr_x{W,M}=8 rho_x−sum_y Re tr(T_xy M_yx)
          =(1/2)sum_incident b_e−(1/2)Delta rho_x.
The trace diagonal commutator equals div j: the forward
K_D block gamma_mu T_e/2 contributes its real trace once,
and the reverse block contributes its negative at y.
All fields are real gauge histories; these are gauge-invariant
site/edge marks. Polynomial range O(d) does not wind, so site
traces and link traces (seam sign included) are seam independent
and translation covariant. The exact decomposition retains
both signs of the bare negative mass and all sectors. It is not
a multiplication of the fermionic field by a new physical
renormalization or a dropping of a contact.

## 2. Magnetic counting and the actual negative-mass component

Use the native good singular count from [subpole_bare_scalar_angles.md](subpole_bare_scalar_angles.md)
(B2)-(B4), also R82-R83: # singular values <=s on Gamma is
<=C(1+V s²) for s>=c/beta, independently of U, V=N^4.
At these s the finite-size 1 is absorbed in V s² for large N.
Let P_s be the spectral projector of Q for a dyadic singular band
[s,2s), with s running between c'/beta and a fixed top constant.
All bounds below use only fieldwise good Gamma, and hold for m
uniform in the strip. For v in its range, Re<Dv,v> =
< Wv,v>+m ||v||² gives <v,Wv><=(2s+|m|)||v||²<=C s||v||².
Also ||K_D v||<=||Dv||+|m| ||v||+||Wv||<=C sqrt(s)||v||,
using W>=0 bounded, ||Wv||²<=||W||<v,Wv>.
Thus
```
rank P_s<=C V s²,   Tr W P_s<=C V s³,
||B P_s||²+||K_D P_s||²<=C s.                           (2)
```

The scalar density of this projector rho_s(x)=tr_x P_s obeys two
further bounds that exploit actual gauge-covariant gradients.
First, the scalar discrete four-dimensional torus Sobolev inequality
is ||f||_4²<=C(sum_e |f(x)-f(y)|²+N^-2||f||_2²).
For example extend the scalar piecewise multi-affinely from lattice
values on unit cubes to the continuous side-N torus; finite-dimensional
norm equivalence on the unit cube bounds the continuous L4 below by
the lattice L4 (sum with fixed multiplicity), and the continuous
gradient and L2 above by the discrete energy and L2. Apply continuous
four-dimensional H1 Sobolev with scale-invariant constant (rescale
unit torus; include N^-2 mass term). For a spin-color vector v use
f=|v| and the reverse triangle inequality
| |v_x|-|v_y| |<=||v_x−T_e v_y||, including unit seam signs.
Hence on the range P_s, ||v||_4²<=Cs||v||² by (2).
Every site evaluation operator P_x P_s therefore has norm squared
<=Cs; summing its at most twelve squared singular values gives
rho_s(x)<=Cs, **pointwise**.

Second, the magnetic Rumin density inequality for any orthogonal
projection P is
```
sum_x rho_P(x)^(3/2) <= C Tr(W P)+ C N^-2 Tr P.          (3)
```
Here is a finite proof with the periodic zero-mode price included.
The native diamagnetic heat walk diagonal for W is bounded by
C((1+t)^-2+N^-4), for unitary adjoint transports and spin signs,
by domination by the ordinary periodic heat walk. For
E_lo=1_(W<=u), 0<u<=fixed constant, use E_lo<=exp(1)exp(-W/u)
to obtain tr_x E_lo<=C(u²+N^-4). Write P_x P as the sum of
P_x E_lo P and P_x E_hi P. In Hilbert-Schmidt norm the low
piece is <=sqrt(tr_x E_lo). Thus, if rho_P(x)>=C' N^-4
with a sufficiently large constant C', then for
0<=u<=c sqrt(rho_P(x)) the low norm is <=sqrt(rho_P)/2.
(The small c keeps u in the stated heat-bound domain; rho_P<=12.)
The high squared norm is then >=rho_P/4. Integrating u gives
c rho_P^(3/2). But sum_x int_0^infty ||P_x E_hi(u)P||_HS² du
=Tr(WP) by the spectral theorem. For the other sites,
rho_P^(3/2)<=sqrt(C')N^-2 rho_P. This proves (3).
Applying to P_s using (2) and N^-2<=s yields
```
V^-1 sum_x rho_s(x)^(3/2)<=Cs³,  sup_x rho_s(x)<=Cs.      (4)
```
The Fourier-translation average is not used to assume independent
gauge histories.

For M positive, M P_s<=s^-2 P_s. For p>3/2, (4) gives
V^-1 sum_x (s^-2 rho_s)^p<=C_p s^(3/2-p).
Taking the normalized L^p norm then Minkowski over bands, using a
geometric series with smallest s≈beta^-1, proves on Gamma
```
||m rho||_(L^p_x) <= C_p beta^(-3/(2p)) (p>3/2),
||m rho||_(L^(3/2)_x)<= C beta^-1 log beta,
sup_x |m rho_x|<=C.                                     (5)
```
Use the normalized per-site norm. In particular p=2 gives
beta^-3/4 for the actual negative mass-density mark, rather than
the growing estimate obtained from a global Tr Q^-2 alone.
For any fixed p the all-field polynomial cap and rare Gamma^c
are superpoly after expectation. Translation invariance of mu_r
lets (5) bound a fixed site, or finitely many marks. The original
bounded gauge mark has the same moment up to superpoly by R78
(normalized signed moments, not a signed Lp norm). We still do
not bound its physical normalized long covariance.

**An actual global mixed covariance consequence.** At the common
selected mass (or averaging individual masses) use the R78/R87
positive gauge covariance operator bound for centered q_r,
0<=C_hat<=M_m, M_m=O(beta^(15/16)) at selected mass and in
mass average. With A_0=m rho_0 (or its fixed factor 1/2), any
normalized site test h obeys, by covariance Cauchy,
|sum_x h_x Cov(q_(r,x),A_0)|²<=M_m ||h||_2² Var A_0.
Taking the dual norm on the full periodic lattice and using (5),
```
sum_x |Cov_(mu_r)(q_(r,x), m rho_0)|²
                <= C M_m beta^(-3/2).                  (5a)
```
This is O(beta^(-9/16)) on the common selected mass; its mass
average has the same bound, and Jensen bounds the squared norm
of the mass-averaged kernel too. It survives the original signed
bounded-gauge-history comparison up to superpoly (q_d/M and
all polynomial volume factors paid). In particular the mixed
covariance with this separate negative-mass sector tends to zero
in *unscaled full lattice l2*, not merely pointwise. We do not
claim it pays the physical a^-2 price of H3 or bounds the
mass-sector self covariance in a^-scaled units.

## 3. Positive kinetic edge density and the density Laplacian

The following normalized spatial averages are fieldwise on Gamma;
the same argument will pass to the actual law. For any positive
band block Z_s=P_s Z_s P_s with ||Z_s||<=w_s,
b_e(Z_s)<=w_s b_e(P_s). From (2), the complete edge-space
projector matrices give sup_e b_e(P_s)<=Cs (finite rank of a
link block and ||B P_s||²), and
V^-1 sum_e b_e(P_s)=2 V^-1 Tr W P_s<=Cs³.
Hence for any fixed 1<=p<2,
```
||b_e(Z_s)||_(L^p_e) <= C_p w_s s^(1+2/p).             (6)
```
The average is normalized by 4V (constant factors in the previous
display harmless). With w_s=s^-2 the sum over dyadic bands is
uniform since exponent 2/p−1>0. Thus the actual kinetic density
has a uniform L^p bound for all p<2 (not stated at p=2).

For the density difference define rho_Z(x)=tr_x Z. For positive
Z, the two Hilbert-Schmidt vectors P_x Z^1/2 and T_e P_y Z^1/2
have squared norms rho_Z(x),rho_Z(y), squared difference b_e(Z).
Cauchy yields
```
|rho_Z(x)−rho_Z(y)|² <= 2(rho_Z(x)+rho_Z(y)) b_e(Z).
```
For Z_s use rho_Z<=w_s rho_s, its average<=C w_s s²,
its cap<=C w_s s, and average b<=C w_s s³. Consequently
the L1 of the edge difference is <=C w_s s^(5/2) and the
L2 is <=C w_s s². Interpolate: for 1<=p<2, set
alpha=1/p−1/2>0, obtaining
```
||rho_Z(x)−rho_Z(y)||_(L^p_e) <= C_p w_s s^(2+alpha).    (7)
```

Now compare to the regularized positive Q resolvent
M_delta=(Q+delta² I)^-1, defined on all real fields.
On Gamma the positive difference Q^-1−M_delta has band weights
w_s<=C s^-2 min(1,delta²/s²). The intermediate M−Q^-1
difference costs a superpoly uniform operator error on Gamma,
hence in every bounded site/link trace. Summing (6),(7) for the
resolvent difference on the dyadic bands, for delta>=c/beta, yields
```
||b(M)−b(M_delta)||_(L^p_e) <= C_p delta^(2/p−1)+sp,
||grad rho(M)−grad rho(M_delta)||_(L^p_e)
                        <= C_p delta^alpha+sp.          (8)
```
Each sum below delta is a geometric series with positive exponent,
above delta multiply by delta²/s² and the exponents are <2.
Unconditionally use the same mu_r and bad polynomial bounds
(including M_delta<=delta^-2), all superpoly. Transfer
to fixed edge by translation, or to original normalized moments
for bounded probes.

For actual weak local comparison use the R84 true plaquette moments,
E_mu_r(1−1/2 tr_fund U_p)<=C/beta (the native full_absolute_curvature_law.md
at 548321c0, blob 612162750d7539ff8252e99c5d1d2e3c617729,
and R78 restoration). Around a fixed link embed a box of radius
L0=ceil(beta^(1/16)); gauge align along coordinate tree rooted at
a corner and move any seam outside the box by site signs.
By commuting the ordered steps, each internal link chord is bounded
by the sum of all box plaquette chords. Thus expected chord
sup<=C L0^4/sqrt(beta), as in (B4). This is an actual average,
NOT an assumption all fields are uniformly weak. Let D0 denote
the flat massless periodic matrix with same stencil; inside the
box its difference from D after alignment is bounded by C(chord
sup+|m|). Introduce Hermitian dilation J(D)=[[0,D],[D*,0]]
of range one. At ±i delta, weighted resolvent norm<=C/delta
with exponent c delta in lattice distance, since finite-range
weighted perturbation O(delta) and Hermitian spectral gap to
±i delta. Resolvent identity split into inside box and outside
(as B4, allow fixed two-site loss at the marked endpoints) bounds
the expected difference of each requisite site/neighbor block
of (J−i delta)^-1 by
C delta^-2(L0^4/sqrt(beta)+beta^-1+exp(-c delta L0)).
Since the Q block of (J²+delta²)^-1 equals M_delta, use
((J-i delta)^-1−(J+i delta)^-1)/(2 i delta).
The analogous block difference costs C delta^-3 times the
same bracket. The b_e comparison additionally uses local link
chords times the flat M_delta bound C delta^-2, absorbed.
The density gradient has zero flat counterpart. All differences
have uniform cap C delta^-2, so
```
||b(M_delta)−b^flat_delta||_(L^p(mu_r)),
  ||grad rho(M_delta)||_(L^p(mu_r))
 <= C_p [delta^(-2(p-1)-3)
        (L0^4/sqrt(beta)+beta^-1+exp(-c delta L0))]^(1/p).
                                                               (9)
```
Choose delta=beta^-1/20. Then L0^4/sqrt(beta)=O(beta^-1/4),
delta L0>=beta^1/80, so (9) is O(beta^(-(2-p)/(10p))).
Combining (8),(9) yields the **actual measure** estimates
```
||b_e(M)−b^flat_delta||_p <= C_p beta^(-(2-p)/(20p)),
||rho_x−rho_y||_p <= C_p beta^(-(2-p)/(40p)), 1<=p<2.    (10)
```
The second bounds Delta rho via its eight edge differences at
the same site. Periodic flat b^flat_delta, independent of e
by translation/hypercube, is
12 N^-4 sum_l 2(1−cos l_mu)/(Q_0(l)+delta²) in our conventions.
It stays bounded because Q_0(l)>=2 sum_i(1−cos l_i) exactly.
It tends to its finite Brillouin integral as N→∞ and delta→0:
the zero-momentum edge numerator vanishes; away from any fixed
ball near zero the integrand tends uniformly and Riemann sums
converge, the ball has uniformly small discrete fraction.
No claim that this is a physical continuum kinetic mark with
renormalization; it is the true bounded-bare spectral carrier.

## 4. Actual curvature factor in the kinetic current divergence

There is a separate genuine gain for the K_D commutator in (1);
it is not an assertion of smallness of each unsummed j_e.
For selfadjoint band block Z_s with support P_s and norm<=w_s,
Cauchy on local Hilbert-Schmidt blocks gives
```
|tr_x(K_D Z_s)|<= w_s sqrt(rho_s(x) kappa_s(x)),
kappa_s(x)=tr_x(K_D P_s K_D^*).
```
The mean kappa_s<=Cs³ by (2) and rank. Using mean rho_s<=Cs²
and cap rho_s<=Cs, the L1 and L2 of the trace are bounded by
C w_s s^(5/2), C w_s s² respectively. Because K_D^*=-K_D,
tr_x[K_D,Z_s]=2 Re tr_x K_D Z_s; same bound.
Interpolation and the same dyadic weights as (8) give
||tr_x[K_D,M−M_delta]||_p<=C_p delta^alpha+sp
on average in the true law, alpha=1/p−1/2 (1<=p<2).
This uses the first-order K_D singular-band gain, not an
unweighted local trace of M.

For the regularized part put M'_delta=gamma5 M_delta gamma5
=(D D^*+delta²)^-1, using gamma5 Hermiticity.
Q−D D^*=2[W,K_D]. Since gamma5 K_D gamma5=−K_D and
gamma5 commutes with the site trace projection,
```
tr_x[K_D,M_delta]=1/2 tr_x[K_D,M_delta−M'_delta],
M_delta−M'_delta=−2 M_delta [W,K_D] M'_delta.            (11)
```
Thus in this trace the flat commuting contribution cancels
before the bound. The Schatten p-ideal inequality
||[K_D,M_delta−M'_delta]||_(S_p)
<=C delta^-4 ||[W,K_D]||_(S_p) holds for p>=1.
For any matrix H, sum_x |tr_x H|^p<=12^(p−1)||H||_(S_p)^p:
pinch H to diagonal site blocks (average conjugation by
diagonal independent phases, contractive by convex Schatten
norm), then use finite-dimensional trace inequality.
In W and K_D the same-direction signed shifts and their
inverses commute. Every pair of distinct directions has
[T_i,T_j]=(Ad(U_p)-I) times a unitary two-step shift, with
the plaquette rooted/reoriented accordingly; spin multipliers
are bounded. This is the exact difference between two paths,
including seam signs which cancel around the plaquette.
Consequently
V^-1 E||[W,K_D]||_(S_p)^p<= C_p beta^(-p/2):
each diagonal multiplier's Schatten sum is the sum over
fixed-dimensional blocks, use (finite number of pairs)
triangle/convexity and ||Ad(U_p)-I||<=C sqrt(1−halftrace U_p).
Use concavity for p/2<=1 and the actual R84 energy moment.
There is no uniform small plaquette assumption or replacement
with a pure gauge law. Divide by V, use translation and
combine (11) with the band bound:
```
||div j_x||_(L^p(mu_r)) <= C_p(delta^alpha+delta^-4 beta^-1/2)+sp.
```
Choose delta=beta^(-1/(8+2 alpha)) (independent of the choice in
section 3; both compare the SAME M). For each fixed 1<=p<2,
```
||div j_x||_p <= C_p beta^(-alpha/(8+2 alpha)).            (12)
```
In particular the true L1 divergence vanishes as beta^-1/18.
The singular-band kinetic gain and explicit curvature commutator
are essential; an estimate of arbitrary local bounded covariance
does not give (12). The proof says nothing about the physical
transfer eigenvalues; all probabilities above are on the gauge
history law. Individual j_e can still be large.

## 5. Singular-band truncation of the complete scalar mark

There is a stronger direct estimate for the full q mark, which
uses its actual Clifford symmetry rather than separately pricing
(1). On Gamma let H=gamma5 D; H is Hermitian and Q=H². Thus
D P_s D^*=gamma5 H P_s H gamma5<=4s² gamma5 P_s gamma5.
For a selfadjoint band block Z_s=P_s Z_s P_s, ||Z_s||<=w_s,
the same local Hilbert-Schmidt trace inequality as above implies
```
|tr_x D Z_s| <= w_s sqrt(tr_x P_s tr_x(D P_s D^*))
              <=2 s w_s rho_s(x).
```
The right and left local spectral-density caps coincide under
the sitewise unitary gamma5. With (4), for p>=3/2,
||s^-1 rho_s||_(L^p_x)<=C_p s^(3/(2p)); for p<=3/2 use
the L^(3/2) bound C s. Apply this inequality to the positive
band difference Q^-1−M_delta and replace Q^-1 by M with its
superpoly error on Gamma. Each dyadic term gains the additional
min(1,delta²/s²); summing below and above delta gives, at any
fixed 1<=p<infty and c/beta<=delta<=1,
```
||q_(d,x)−(1/2)Re tr_x D M_delta||_(L^p(mu_r))
       <= C_p delta^min(1,3/(2p))+sp.                    (13)
```
All bad fields use bounded polynomials / the regularized inverse,
not the true inverse there. No new G or law. At delta=beta^(-3/4)
this difference has L² O(beta^-9/16); by the same dual covariance
bound as (5a), its mixed centered covariance against q_r has
full-lattice squared l2 norm <=C M_m beta^-9/8 =
O(beta^-3/16) using even the prior selected/averaged M_m.
This is actual unscaled mixed-covariance smallness for a
spectral regularization of the complete scalar mark, not an
allocation of physical transfer energy or an H3 estimate.

## 6. Scope and remaining input

Together (1),(5),(10),(12) isolate the positive kinetic mark and
show that the mass and divergence parts of the actual neutral
scalar source vanish in the stated bare local norms; the kinetic
mark has controlled convergence to its flat constant in L^p for
p<2. This differs from the earlier B1/B4 and R83 bare q/force
estimates, which did not control the positive density, separate
kinetic term or explicit curvature-driven divergence in this way.
The full original q identity and any restoration of the three
terms must be retained. These rates are polylogarithmic in a^-1,
NOT sufficient after physical a^-3 sources or a^-2 H3 covariance.
One still needs an estimate of the Fourier covariance of the
long retained gauge histories, now of the kinetic and derivative
marks with their actual cross terms. The current result does
not license a spectral bound on each separate mark from that
of q, because cancellations may occur. No D06 completion, no
new G, no mass tuning, no transfer to overlap. Finite algebra
checks support identities, not the Sobolev/analytic proof.
