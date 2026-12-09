# R94. Uniform coercivity for a growing width-one Wilson-rectangle score dictionary

Issue #300 (D06), PR #303, November Wilson–Majorana; human operator Renko6626.
Native Dot Astra r94_rect, independently of the referee, no Codex. Task branch
input `54affc94e0b621373a2495bf75c22a664a1f3655`; frozen acceptance
`496b64b7c802cf87e13431a8b22630ea45a352a2`. No change of physical source
or milestone status. This prices the entire projection onto a growing family;
it gives **no lower bound on how much of the unknown far scalar that family captures**.

## Inputs, domain, and result

Use the same positive full-link compression
`compressed_gibbs_heatbath.md` (69cec95f49d52927e6a12e564e7cd27e2de68d43),
the signed all-AP strict-subpole common event, PR #53 at
548321c0d44bf166c895ad11d69bf25978425a54
(`critical_mass_subpole_signed_chessboard.md`, f2f17d338387bba7ef075c905fcffe116fae9151),
and the same-source restoration of R78. Exact inputs at the task pin:
R84 `center_quotient_covariant_transport.md` cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9
(fixed moments of one elementary deficit), R92 `actual_action_pressure_floor.md`
9d077dea4289be49fcca78e4c6698649c8f50e8a (9)–(14),
R93 `actual_action_score_gap.md` 89cdafc80345be75b1e5966966580494d0f60562
(Bochner, correlated drift bounds), `actual_action_score_projection.md`
f1fc03c62838a9a1bc052727acfc0063f7b51858 §§1,6 (local IBP and physical pairing).
Compatible large torus, V=N^4, beta=4 log(N)/K, fixed K or allowed compact
interval, -b2/beta <= m <= -b1/beta, 0<b1<b2<b_pole, fixed physical P=Na
or admitted joint calendar of R78. All constants may depend on the strict
compact strip; no pressure or mass selection. Let r=O(beta² log beta)
be the compression range. Write the actual positive law as
mu proportional to exp(-beta E+F_r) dHaar, E the elementary Wilson action,
and mathcal L=Delta+grad(-beta E+F_r).grad, on all stored links.
Real left-multiplication tangent generators T_a=-i sigma_a/2, orthonormal;
this is an auxiliary diffusion, not a physical energy operator.

Let 1<=L<=beta^eta, 0<eta<1/10, integer and N>4L+8. Enumerate a rectangle
once by its componentwise minimal chart vertex x (the lower-left corner),
its coordinate plane and its side lengths. Include the ordinary unit square
in each of six planes and both 1-by-l and l-by-1 for each 2<=l<=L.
Use each perimeter's fundamental deficit I_R=1-c_R,
c_R=Re tr(U_R)/2, independent of base point/traversal orientation.
There are 6+12(L-1) shapes per site; translations and signed proper
coordinate permutations preserve the roster by reanchoring.

For scores S_(x,t)=mathcal L I_(x,t), let G(k) denote the Gram of
the joint V^(-1/2)-normalized Fourier smears. Uniform in every k,
the actual **static score Gram** satisfies
```
                     g Id <= G(k) <= C L^5 Id,       g>0.                 (1)
```
The lower bound does not deteriorate with the number of shapes. The key
is an exact corner difference in the mixed Hessian, rather than a
triangle inequality that loses a factor L. For O=(centered actual q_r,
alpha centered e_s), alpha=8c_r^flat as in R91/R93, the covariance of
its exact projection onto the translates of this entire dictionary obeys
```
 |K_ij(h)| <= C e^(-c d_infty(h)/D) sqrt(Var O_i Var O_j),
 ||E_mu[Pi O_i(x) | exterior of b-ball]||_2
             <= C e^(-c b/D) sqrt(Var O_i),
 D = (1+r+L) L^(5/2).                                                    (2)
```
A ball refers to stored links by base site; constants absorb the one-link
margin. These estimates include all six elementary projections as subspaces
but are proved for the entire enlarged dictionary, not by monotonicity
of a signed angular pairing.

## Exact separation of all shapes in the mixed Hessian

Fix complex v_t, w_(x,t)=exp(ik.x) v_t, A=sum_(x,t) w_(x,t) I_(x,t).
Denote its complexified real Hessian by H. Its squared Hilbert–Schmidt
norm is the sum for Re and Im. For distinct link coordinates e,f the
3-by-3 block H(e,f) is the mixed ordinary derivative in two independent
product factors. Color changes below are orthogonal frame changes *at the
given history*, frozen in the two-parameter derivative, not derivatives
of a chosen gauge frame.

For l>=2 take its two short parallel links at opposite ends, based at x and
x+l mu for a mu-long strip with short links in nu. They determine the
unique rectangle of our roster that contains both. If these links were
on parallel long sides, their transverse displacement would be one;
if on the same side it would be zero. Hence they are the short end links;
the torus bound distinguishes a length l from N-l. The pair identifies
its plane, anchor, shape and hence weight. Cyclically orient the loop so
its word reads U_e A_0 U_f^(-1) B_0 (or reverse its traversal first).
Set C_0=U_e A_0 U_f^(-1). The varied word is
exp(tX) C_0 exp(-sY) B_0. For Y=Ad(C_0^(-1))X it is
exp(tX) exp(-sX) U_R; thus at X=T_a its mixed deficit derivative is
-c_R/4 (T_a²=-Id/4). Using all three paired color entries bounds the
squared block norm from below by (3/16)|w_R|² c_R². These unordered
parallel-link blocks are distinct among all long rectangles.

For a unit square in positive mu,nu through x, write e=(x,mu),
f=(x,nu), e'=(x+mu,mu), f'=(x+nu,nu). At this history take
X'=Ad(U_e^(-1))X, Y'=Ad(U_f^(-1))Y. For the **whole** superposition,
```
 H(e_X,f_Y) - H(e'_X',f_Y) - H(e_X,f'_Y')
                     = w_(x,mu nu,1) Hess I_unit(e_X,f_Y).               (3)
```
Indeed, loops containing adjacent positive e,f must turn at their common
vertex; their lower-left corner is x in the two directions. Loops containing
e',f have horizontal (mu) span at least two: the positive mu segment runs
from mu-coordinate 1 to 2, while f is at 0. Thus they are mu-long strips,
f on their left short side (it cannot be the right short side), e' on
the lower rail; their anchor is exactly x. These are **all** the mu-long
members previously present in the first block. Switching the insertion
on the long straight side to its next link changes no mixed derivative:
exp(tX) U_e U_e' = U_e exp(tX') U_e'. This word equality holds for every
independent variation of f. It also holds for the inverse ordered side by
inverting both products. The (e,f') block cancels just the nu-long family
in the same way. This proves (3) even with complex Fourier phases: the
matched terms have the identical anchor and coefficient. For X=Y=T_a the
remaining unit deficit derivative is exactly -c_unit/4 by fixing its
corner as beginning and end.

Squaring (3) costs at most three times the sum of the three block squared
norms, including after orthogonal color changes. Multiplicities stay bounded
by an absolute constant: in each plane an outgoing base pair fixes x, and
each shifted-test pair has bases differing by one step along a specified
axis and also fixes x; the parallel long witnesses cannot occur among the
perpendicular corner tests. In particular this estimate does not sum L
long error terms per unit square. Combining the long and elementary tests,
```
                      ||H||_HS² >= c sum_R |w_R|² c_R².                    (4)
```
No lower bound on c_R in each configuration is required.

## Actual drift costs and all-frequency conditioning

For any strip R of l faces, U_R is the ordered product of l conjugated
elementary plaquettes (telescope from one end, adding one adjacent face).
Bi-invariance and the triangle inequality in the fundamental chordal
matrix norm imply ||1-U_R||_HS <= sum_faces ||1-U_p||_HS.
Since ||1-U_p||_HS²=4 I_p, R84 singleton fixed moments and Minkowski give,
for j=1,2,4,
```
  || ||1-U_R||_HS ||_(2j) <= C_j l/sqrt(beta),
  E c_R² >= 1-2 E I_R >= 1-C L²/beta.                                   (5)
```
No growing-order moment and no probabilistic independence. For a single
real tangent on an incident link, the derivative of the trace pairs a
transported traceless generator with U_R-Id, so |grad_e I_R| is bounded
by C||1-U_R||_HS. Each shape of length l includes any e for at most 2l+2
translations. Minkowski and Cauchy over shapes, using at most twelve
shapes per l and sum_(l<=L) l^4=O(L^5), show, for xi the gradient of
either real component of A,
```
      || |xi_e| ||_(2j) <= C_j L^(5/2) ||v|| / sqrt(beta), j=1,2,4.         (6)
```
Every individual nonzero Hess block of I_R has bounded entries (distinct
factors: two insertions of bounded generators; same link: symmetric
second derivative on its geodesic). There are O(l) possible f for an
incident R, so each Hessian row has absolute sum bounded by
C sum_t (1+l_t)^2 |v_t| <= C L^(5/2)||v||. Its squared l2 norm costs at
most the squared row sum; hence ||H||_HS²<=C V L^5||v||².

Apply integrated weighted Bochner to each real component exactly as in
R93. Positive Hess square is (4), Ric is nonnegative and bounded above
by C sum_e |xi_e|². The Wilson Hessian acts on the **elementary** E:
fieldwise absolute bound C sum_e |xi_e|², and lower bound
-C sum_p sqrt(I_p) sum_(e in p)|xi_e|² (R93 transported SU(2)
commutator/square computation). By (5),(6), beta times its expectation is
bounded above by C V L^5 ||v||², below by -C V L^5 beta^-1/2 ||v||².
For the actual fermion Hessian repeat R93's good jet (no decoupling):
the two absolute trace terms cost C sum_e |xi_e|²(1+h_e), where on the
common good event h has normalized link/field L^(4/3) norm
<= C sqrt(beta log(2+beta)). Pair with (6) at j=4. On the bad set the
compressed all-field jets have fixed polynomial N price, tangents bounded
deterministically by C L^(3/2)||v|| via per-shape link incidence and
bounded first derivative; hence polylog factors preserve the superpoly
complement bound. Total negative drift, after division by V||v||², is
at most C L^5 beta^-1/2 sqrt(log(2+beta))+sp, tending to zero for
eta<1/10. By (4),(5) the normalized Hessian square is >=c>0 since each
shape occurs V times. The upper terms are O(L^5). Thus the Fourier Gram
of the centered scores obeys (1), without conditional convexity,
spectral assumptions on mathcal L or the physical transfer, or use of
the overlap regulator.

## Screened projection, conditional means, original full source

Let C(k)=hat Cov(O,O), B(k)=hat Cov(O,S), G(k) as above. Fourier and
centering conventions are those of R93 §1. Haar IBP gives mean-zero
scores and covariance of a differentiated mark as a negative gradient
overlap. The gradient of I_R uses the perimeter only; S_R reads at most
O(r+L) from its anchor, including full local drift. Thus all component
kernels of B,G have exact support radius at most W=C(1+r+L), independent
of the number of components. The covariance of the full L²(mu)
orthogonal projection is K=B G^(-1) B*, with 0<=K<=C by the joint
Gram. Set u=C_1 L^5>=2g so spectrum G lies in [g,u]. For integer J>=1
write T_J for the Chebyshev polynomial of the first kind and put
```
 r_J(s) = T_J((u+g-2s)/(u-g)) / T_J((u+g)/(u-g)),
 p_J(s) = (1-r_J(s))/s .
```
Since r_J(0)=1 this is a real polynomial p_J of degree <=J-1, with
the removable value at zero. On [g,u] its residual has modulus <=
min(1,2 exp(-2J sqrt(g/u))): |T_J|<=1 on [-1,1] and
arcosh((u+g)/(u-g))=2 atanh(sqrt(g/u))>=2 sqrt(g/u).
Set X_J=B p_J(G) Shat in Fourier. The covariance of the residual
O-X_J is C-K_J, K_J=B[2p_J(G)-G p_J(G)^2]B*. The projection
approximation error covariance is exactly
```
 K-K_J=B G^(-1) r_J(G)^2 B*
       <= min(1,4 exp(-4J sqrt(g/u))) C.                                  (7)
```
All products keep their displayed order. Monotonicity of K_J in J is
not needed. K_J and the convolution multiplier of X_J have
support radius O((J+1)W) by polynomial degree. Realness and proper
hypercube equivariance follow from invariance of the entire translated
roster, including its reanchoring phases. The marks X_J are admissibly
bounded: on the spectrum |p_J|<=2/g, ||B||<=sqrt(u ||C||),
sup||C||<=C V max_i Var O_i; normalized Fourier inversion and at most
V times O(L) summands give fixed polynomial N price since S_R has
polynomially bounded all-field derivatives for the compression. These
bounds also apply with p_J replaced by G^-1 (the multiplier then need
not be compact). Thus bounded-observable signed restoration does not
exchange a possibly exponentially large monomial expansion term by term.

For d(h) large compared with W choose J=floor(c_0 d(h)/W) with
c_0 small enough that K_J(h)=0. Invert (7) with 1/V and Schur/Cauchy
sum over the modes; V^-1 sum_k sqrt(C_ii C_jj)<=sqrt(Var O_i Var O_j).
For smaller distances use the trivial PSD site bound. This gives the
first assertion of (2). For an active b-ball choose the corresponding
J=floor(c_0 b/W) with room for full perimeter links of all scores in
X_J. With the outside held, E_mu[mathcal L I_R | exterior]=0 if all
derivative links of I_R are active (conditional Haar IBP, regardless of
whether the drift reads outside). Contract the L² approximation error
(7) to obtain the second assertion of (2).

The original angular test psi_bar in R61/R78 is guarded, smooth with
jets through degree three vanishing at the origin. The exact projected
block costs at most
```
  |a^-2 sum_h K_ij(h) psi_bar(ah)|
   <= C_psi a² D^8 sqrt(Var O_i Var O_j) = o(1)                         (8)
```
using the four-dimensional shell count, the quartic test remainder,
and R93's beta-polynomial site variances. At a fixed separated physical
distance the price is superpolynomial on both stated calendars. No
operator projection or reflection positivity on the original signed
functional is asserted: (1)–(2) describe the actual positive
representative; the bounded covariance split/addback and comparison
recover the originally normalized physical observable with its already
paid errors. The point-to-set assertion itself is for mu. Exactly
Cov(O)=Cov(Pi O)+Cov((1-Pi)O) at *all* translates by stationarity and
orthogonality. We have not estimated the remaining part at physical
precision, proved exhaustion of q by these scores, tuned the critical
mass, or proved D06/D10. There is no route-level counterexample here.
