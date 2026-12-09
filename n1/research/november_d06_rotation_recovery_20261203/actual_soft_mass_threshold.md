# Actual Wilson scalar-source two-soft threshold and higher anisotropy jets

Issue #300 D06 / PR #303, Wilson–Majorana only, human operator Renko6626.
Input c62eaefc7b5c569e7d430226c979055c369d3400; frozen D06 at
496b64b7c802cf87e13431a8b22630ea45a352a2. Native Dot root and native
Astra wilson_coefficient (threshold, normalization and independent compression
route), with separate review. No Codex. This strengthens the actual flat-source
curvature matching of [R90](actual_mass_slice_residual.md), not a smooth-field
substitute for the fluctuating law. It fixes the coefficient, including its
nonzero negative-mass singularity, and identifies the leading rotationally
invariant part of every fixed higher two-soft opposite-momentum jet. It does
not prove source covariance or a tuned continuum limit.

## 1. Exact source, normalization and flat momentum matching

Use the native signed strict subpole mass interval m in [-b2/beta,-b1/beta],
0 < b1 < b2 < b_pole, beta=4 log(N)/K, all-AP spin seams, original
Wilson gauge field and one adjoint Majorana. The relevant owner input is
PR53@548321c0d44bf166c895ad11d69bf25978425a54,
n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md,
blob f2f17d338387bba7ef075c905fcffe116fae9151 Eq(1)-(5).
Compression is exactly [R78](compressed_gibbs_heatbath.md), blob
69cec95f49d52927e6a12e564e7cd27e2de68d43, sections 1-2:
F_r=(1/4)Tr L_{d,r}(D_m^*D_m), q_{r,x}=partial_{m_x}F_r,
d=ceil(beta^3 log beta), r=ceil(C beta^2 log beta).
Write S=O(beta^2) for the uniform real local q bound. No modification of
the Pfaffian, physical mass normalization, or source family.

In four-dimensional lattice units at the identity field,
D_m(l)=M(l)+i sum_mu gamma_mu sin l_mu, M=m+sum_mu(1-cos l_mu),
with Hermitian Euclidean Clifford matrices. G=D_m^-1. Put
w_mu=1-cos l_mu, W=sum w_mu. The exact scalar denominator is
m^2+2(1+m)W+2 sum_(mu<nu) w_mu w_nu, in particular >=m^2
when -1<m<0, uniformly even at the AP-shifted mesh. Choose the
fundamental Cartan unit generator i sigma3/2; the adjoint covariant shift
has charges e=0,+1,-1 in a constant Cartan phase. Write T_R=sum e^2=2.
Take independent gauge variations along link midpoint plane waves
A_mu(x)=t exp(i k dot (x+mu/2)), A_nu(x)=s exp(-i k dot (x+nu/2)).
These denote the complex bilinear extension of real directional derivatives,
not finite nonunitary fields. A charge-e vertex carries e times
V_mu(l+k/2)=sin(l_mu+k_mu/2)+i gamma_mu cos(l_mu+k_mu/2);
two opposite waves on the same link have zero total momentum and the
second derivative W_mu(l)=cos l_mu-i gamma_mu sin l_mu. Different directions
have zero second link derivative. These follow by differentiating the
forward/backward factors of the original Wilson hopping. Real bounded cosine
and sine profiles suffice by bilinearity. The free momentum mesh is the
all-AP shift of 2pi Z^4/N, and k is a periodic mesh momentum. The Majorana
log derivative is half the Dirac log determinant derivative: on the real
invertible flat neighborhood (1/4)Tr log Q= (1/2)log |det D|, and no
configuration-dependent normalization enters this Hessian.
For the normalized uniform gauge Hessian of the exact log Pfaffian at
flat field, differentiation of log determinant (including seagull) gives
```
Pi^N_mu,nu(k;m) =
 (T_R/2) N^-4 sum_l tr_spin[
   delta_mu,nu G(l) W_mu(l)
   - G(l+k) V_mu(l+k/2) G(l) V_nu(l+k/2)] .          (1)
```
Trace cyclicity accounts for either ordering of the two distinct labels.
For real fields the expression is real (or equivalently take the real
bilinear trace extension). The charge-zero block contributes zero. The
seagull is independent of k; dropping it before taking the difference
would be unjustified for the constant part. For the actual compressed
q_{r,0}, let H_mu,nu(k,-k) be R90's flat plane-wave Hessian for these
same Cartan directions. At compatible nonwinding torus sizes, translation
covariance of the local q, together with k+(-k)=0, gives
H = N^-4 partial_m (global F_r gauge Hessian). Here partial_m is the
simultaneous additive shift of every site mass; the normalized source is
therefore exactly q_{r,0}, not a uniform log-mass derivative or a Dirac
source.

**Matching with all fixed jets.** The real cube of parameters (uniform
mass and the bounded cosine/sine gauge variations) of size c|m| around
flat stays uniformly invertible: the flat denominator
M^2+sum sin^2 l >= c (m^2+|l|^2) for small l in the principal BZ,
since for |l|<=|m| the Wilson correction O(l^2) is small and for
|l|>=|m| the sine term dominates. Outside a fixed small ball the m=0
denominator has a positive lower bound (all Wilson doublers carry nonzero
mass). Perturbed operator norm is at most C times cube radius; choose c
small by the singular-value perturbation inequality. B is strictly larger
than the norm by a fixed margin. On this cube the uniform per-volume
difference between F_r and the exact flat-nearby log Pfaffian modulus is
O(exp(-c' beta log beta)): the uncompressed Taylor log tail is
O(beta^2 exp(-c d/beta^2)), compressed tail O(H_d exp(-r^2/d)).
Both fixed-order derivatives of F_r/N^4 on a smaller cube are polynomial
in beta: on affine matrix Taylor labels use polynomial Markov as R78
section 2, and substitute the finite link exponential jets (their
operator norms are bounded for these profiles). Equivalently the
trigonometric-polynomial directional derivatives and polynomial
uniform-mass derivatives give such bounds. The exact log derivatives
per volume are polynomially bounded by repeated inverse differentiation
and ||D^-1||<=C/|m|. For the fixed third mixed derivative use three
finite differences with real step h on the cube: the error between
derivatives is <=C epsilon h^-3+C poly(beta) h, where epsilon is the
uniform function error. Choosing h=epsilon^(1/4) (or any valid
exponentially small upper bound in place of epsilon) proves
```
H_mu,nu(k,-k) = partial_m Pi^N_mu,nu(k;m)
                  + O(exp(-c'' beta log beta)) .        (2)
```
Uniform in every k on the periodic mesh; this is a local flat-nearby
argument, no new global good-history estimate or complex Pfaffian branch.
For fixed k on the mesh, repeated l derivatives of (1) are bounded by
fixed powers of beta. Fourier coefficient decay via repeated integrations
by parts, followed by the shifted-mesh alias sum, gives for any fixed L
an error <=C_L N^-L poly_L(beta) from replacing the mesh sum by the
BZ integral Pi(k;m). Indeed only aliases N times an integer survive,
with a unit-modulus AP sign, and the sum of |integer|^-L is finite for
L>4. The integral is a smooth analytic function of real k near zero.
All its fixed k derivatives and those of H are polynomial in beta;
for H this is the finite read/momentum derivative bound in R90.
Thus (2) matches *all fixed k Taylor coefficients* of H(k,-k) to
partial_m Pi(k;m) with an error smaller than every fixed power N^-1.
For clarity, along any fixed integer direction v, interpolate both
functions at k=(2pi/N) i v, i=0,...,M, for any fixed degree M>=n.
The coefficient of order n uses weights O_{M,n}(N^n); Taylor remainder
after degree M gives O_{M,n}(N^{n-M-1} poly(beta)). To pay any fixed
N power choose M large, and in (2) and alias estimate pay the N^n
factor. A total-degree homogeneous polynomial is determined by its
values at finitely many integer directions (iterated finite differences,
or a fixed tensor-grid interpolation); this gives the multivariate
coefficient statement. The finite moment extraction avoids differentiating
a discrete AP momentum, taking noninteger momenta as torus waves, or
requiring quantized constant magnetic flux.

## 2. Continuum singular part of every fixed opposite-soft jet

In the integral form of (1) set G_c(l)=(m+i gamma dot l)^-1,
V_c,mu=i gamma_mu. Write rho=|m|+|l| on a fixed small ball.
For every fixed multiindex alpha and b=0,1,
```
|partial_l^alpha partial_m^b G| + |... G_c|
       <= C_alpha,b rho^(-1-|alpha|-b),
|partial_l^alpha partial_m^b (G-G_c)|
       <= C_alpha,b rho^(-|alpha|-b).
```
For the second bound use G-G_c=-G(D-D_c)G_c,
D-D_c=O(|l|^2), its derivatives of order h bounded by
C_h rho^(2-h) (higher h harmless for rho<=1); D-D_c independent
of m. The first bounds follow from the gap and inverse differentiation.
For k derivatives at zero the Wilson vertex minus constant continuum
vertex is O(rho), and fixed positive-order k derivatives of the
vertex are bounded. For a fixed total external order n, the
mass derivative of the bubble difference therefore has bound
C_n rho^(-2-n) at k=0: each exact/continuum bubble has two
propagators, one mass derivative and n external derivatives, and
replacing a propagator/vertex gains one rho; terms in which k
differentiates a lattice vertex instead of a propagator gain the same
power. The seagull has no positive-order k derivatives. On the
complement of the small ball all exact Wilson terms are uniformly
bounded, and the continuum mass-differentiated positive-order Taylor
coefficients are absolutely integrable at infinity for n>=2
(the bound C (|m|+|l|)^(-3-n) suffices). Integrating the near ball
comparison in four dimensions gives
```
error at n=2: O(1+log(1/|m|));
error at n=2j>=4: O_j(|m|^(2-2j)).                  (3)
```
Constants may depend on fixed jet order but not on N or m in the strip.
This is a bound on tensors of Taylor coefficients, not merely on their
rotation average. Inversion kills odd total order for H.

For the continuum positive-order coefficients, evaluate the mass
derivative of the bubble difference at k and zero with the same loop
integration. Let s=x(1-x), Delta=m^2+s k^2. The spin numerator for
tr[G_c(l+k)i gamma_mu G_c(l)i gamma_nu] is
```
4[(l+k)_nu l_mu+(l+k)_mu l_nu
     -delta_mu,nu (l+k) dot l - m^2 delta_mu,nu].
```
Use 1/(AB)=int_0^1 [x A+(1-x)B]^-2 dx for positive A,B;
shift u=l+x k. This is justified after mass differentiation in the
difference: at infinity the mass-differentiated trace integrand is
O_m((1+|l|)^-4), so moving a radius-L cutoff by a fixed bounded shift
costs O_m(1/L), and the difference of the two mass-differentiated
integrands is O_{m,k}((1+|l|)^-5). On the shifted ball odd terms
integrate to zero; angular average u_mu u_nu=delta_mu,nu u^2/4.
The angular averaged bubble is four times
```
delta_mu,nu[-1/(2(u^2+Delta))-Delta/(2(u^2+Delta)^2)]
 +2s(k^2 delta_mu,nu-k_mu k_nu)/(u^2+Delta)^2 .
```
Mass derivative of the first bracket is
2m Delta/(u^2+Delta)^3, whose full integral is independent
of Delta because int d^4u/(2pi)^4 (u^2+Delta)^-3
=1/(32pi^2 Delta). Hence the first term cancels with k=0;
mass derivative of the second bracket, including four and the
Majorana minus-bubble factor -T_R/2, yields exactly
```
P_c,mu,nu(k;m) =
 T_R m/(2pi^2) (k^2 delta_mu,nu-k_mu k_nu)
         int_0^1 s/(m^2+s k^2) dx .                 (4)
```
Only the mass-differentiated momentum difference, not the unregularized
undifferentiated vacuum polarization, is being integrated. Formula (4)
is real, differentiable for real k at fixed m !=0, and its derivatives
of order >=2 can equally be read under the absolutely integrable loop
integrals, locally uniformly in k near zero for fixed m.

Expand the geometric series for |k|<2|m|. The degree-2j
homogeneous Taylor polynomial of the actual H at opposite momenta
is, for each fixed j>=1,
```
H_[2j],mu,nu(k,-k) =
  (-1)^(j-1) T_R/(2pi^2) * (j!)^2/(2j+1)!
      * m^(1-2j) (k^2)^(j-1)(k^2 delta_mu,nu-k_mu k_nu)
  + E_[2j],mu,nu(k),                                  (5)
|E_[2],mu,nu(k)| <= C |k|^2 (1+log(1/|m|)) + sp*|k|^2,
|E_[2j],mu,nu(k)| <= C_j |k|^(2j)|m|^(2-2j) + sp*|k|^(2j),
   j>=2.
```
Here sp denotes the matched coefficient error smaller than every fixed
N inverse power; the factorial comes from int_0^1 x^j(1-x)^j dx.
This controls the singular rotationally invariant tensor at every fixed
higher derivative, despite the lattice breaking of full rotations.
For any orthogonal rotation Q, the homogeneous anisotropic defect at
degree 2j>=4 is at most twice the (appropriately Euclidean tensor-norm)
remainder C_j |m|^(2-2j)|k|^(2j), one |m| power smaller than the
leading coefficient scale |m|^(1-2j). The degree-two isotropic structure
is exact by the R90 Ward/hypercube argument, rather than an asymptotic
anisotropic bound. We do not assert a convergent all-order uniform
expansion on rough gauge histories; each fixed jet is controlled at
flat field, and finite-order errors may have order-dependent constants.

## 3. Explicit curvature coefficient and consequence

R90 writes the opposite-momentum two-soft degree-two vertex as
- kappa_r (k^2 delta_mu,nu-k_mu k_nu), with color basis i sigma_a/2.
Equation (5) at j=1 identifies
```
-kappa_r = T_R/(12pi^2 m) + O(1+log(1/|m|))
          = 1/(6pi^2 m) + O(log beta).
```
An independent normalization/sign check (wilson_coefficient) uses
the transverse axis k=p e_1, mu=nu=2: V2 is independent of p and
integration by parts in l1 makes the quadratic coefficient
(T_R/4) partial_m int tr[(partial_1 G)V2 (partial_1 G)V2].
In the continuum comparison write J_c for its integrand; J_c
is jointly homogeneous of degree -4 in l,m, so
m partial_m J_c=-div_l(l J_c). Its small-ball integral is a surface
term. At m=0 and |l|=R the angular trace R^4 J_c is
4(8 n1^2 n2^2-1), using the Clifford relation; S^3 average is
-8/3 because mean n1^2 n2^2=1/24. The sphere normalization is
1/(8pi^2), giving partial_m int J_c=1/(3pi^2 m)+O(1).
The comparison error is O(log(1/|m|)) by (3); this reproduces the
coefficient from (4) with the same sign and Majorana factor.

In particular this coefficient has strictly negative sign for m<0
throughout the admitted strip at sufficiently large beta, and cannot
stay O(1) there. For a real field with only the locally constant
Cartan curvature F^3_12=t, the corresponding quadratic q coefficient
(in units sum_{mu<nu,a} (F^a_mu,nu)^2, rather than a doubled ordered
sum or matrix-trace convention) is -kappa_r/2 =
1/(12pi^2 m)+O(log beta), since the two mixed directional derivatives
of that quadratic equal -kappa_r on the transverse p,-p Hessian.
In the clover convention e=sum_plane average_quadrant(1-1/2 tr_fund U_p),
the leading coefficient of e in the matching is eight times this
curvature coefficient since 1-cos(t/2)=t^2/8+O(t^4). Integrating the
curvature coefficient over [ -b2/beta, -b1/beta ] yields
(1/(12pi^2)) log(b1/b2)+O((log beta)/beta); in this strip the signed
coefficient therefore does not cancel on mass averaging. (This is
an integral of deterministic coefficients, not of covariances.)
This identifies the actual bare source-to-gauge-action mixing from the
one-Majorana nonzero-mass threshold, including its sign. The sign flips
with m, not with m^2, because the source is the additive scalar mass
derivative. It is not a new physical mass calibration. All doublers
have been included in the exact Wilson BZ integral and are regular in
this interval; the singular part comes from l=0 only.
At j=2 the leading fourth-order jet is
-T_R/(60pi^2 m^3) k^2 (k^2 delta-k k), with anisotropic
error O(m^-2 |k|^4); this quantifies improvement over a bare
finite-word derivative bound on this specific channel. Neither
leading term nor remainder proves that the actual fluctuating source
is well approximated by its low-field Taylor polynomial. In particular
the actual covariance C(h) and the weighted intermediate physical
transfer spectrum are still unpaid: R89/R90 limitations remain,
D06 stays partial and the tuned/common D10 hierarchy is open.
