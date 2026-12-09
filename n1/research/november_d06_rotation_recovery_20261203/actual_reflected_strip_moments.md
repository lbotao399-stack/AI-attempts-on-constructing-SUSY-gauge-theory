# Same-law higher moments of straight strips by a central-site reflected square

D06 Issue #300 / PR #303, human operator Renko6626, native Dot root;
input PR303 54affc94e0b621373a2495bf75c22a664a1f3655,
frozen D06 acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2.
This is a Wilson–Majorana strict-subpole result, not a native-overlap
comparison. It improves the rooted rectangle moment used in R93 and
hence the actual low-singular-count/pressure supplier. No assertion
about the physical intermediate transfer band or tuned mass follows.

## 1. Actual reflected pair with a common central short link

Use the original signed all-AP normalized functional omega, and its
positive compressed representative mu_r (R78 compressed_gibbs_heatbath,
blob 69cec95f49d52927e6a12e564e7cd27e2de68d43). Keep the strict subpole
m in [-b2/beta,-b1/beta], 0<b1<b2<b_pole, beta=4 log N/K,
and the R78 fixed/joint physical calendars. Bounded gauge-invariant
observables are compared with a uniform superpolynomial error sp
(smaller than any fixed power N^-1, including polynomial prices).
R84 center_quotient_covariant_transport gives every fixed elementary
plaquette deficit moment E_mu I_p^j <= C_j beta^-j.

Use the exact full unprojected positive trace-class transfer T=M_g K M_g,
P the orthogonal Gauss projection commuting with T, and Z=Tr(P T^N)>0
from native source_transfer_theorem.md at
dca73e7869c364b5a1a712f1da1ce65a6974ef6a,
blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5, (19)-(23).
The all-AP construction on any axis is native
critical_mass_all_ap_reflection.md at
548321c0d44bf166c895ad11d69bf25978425a54,
blob be98d82487246de323997d672db2f502a037ea08,
"The cut". We use its full coherent kernel, not the theorem for
strictly interior individually gauge-invariant insertions as a black box:
the central spatial link is shared, and the individual color entries
are not neutral.

Choose the time axis along the long rectangle side, a spatial short
bond ell, and a segment [-j,j] with j<=N/4. Parallel transport the
adjoint matrix of the short link at time t back to the central two
endpoints along the two straight temporal rails. Call this real
orthogonal matrix X_t, X_0 the central short-link matrix. Their
difference transforms by common left/right orthogonal matrices under
the original gauge transformations at the two central endpoints.
Consequently all norms and the Frobenius contraction of any radial
equivariant transforms of X_j-X_0 and X_-j-X_0 are genuine gauge-invariant
bounded functions of the original histories. The chord
||X_j-X_-j||_HS is exactly the adjoint rectangle chord of length 2j,
with no temporal seam in the segment. Similarly ||X_{+/-j}-X_0|| are
the length-j rectangle chords.

For any fixed p>=2 put M(x)=||x||_HS^(p/2-1)x (M(0)=0).
We need the actual signed reflection inequality
```
omega sum_ab M(X_j-X_0)_ab M(X_-j-X_0)_ab >= 0.       (1)
```
Here is a cut proof including the common slice and colors. Fix temporal
gauge on the open circle with the sole residual holonomy at the remote
cut opposite time zero; all rails in [-j,j] are now identity. The
original gauge-invariant contraction has precisely the expression on
the left of (1) in these variables, with Haar holonomy integral at the
remote seam. Fermions are transformed with the same unit-Jacobian
adjoint change. For N=2n, let A_ab be the open half kernel from time 0
to n obtained by integrating the intermediate spatial histories with
the product of n full T kernels and the bounded real coefficient
M(Ad U_ell(j)-Ad U_ell(0))_ab. This is well-defined Hilbert--Schmidt
at fixed finite cutoff: T(U,V) is a continuous finite-Fock-matrix
kernel on a compact space, M_g is bounded, and the coefficient
bounded. The coefficient is allowed to depend on the endpoint U(0):
it is a scalar gauge coefficient multiplying the kernel at that
endpoint and commutes with the split positive M_g(U(0)).
Under reversal in the central slice, T(V,U)=T(U,V)^*, and a real
gauge coefficient is reflected without a Fock sign. In the gauge-fixed
half, the two rails simply carry the endpoint component to
the same central orientation. The negative half kernel is A_ab^*,
including the shared U(0) integration. There is NO insertion of P at
the central slice or between colored factors. The original sum of
Frobenius products sews to
```
Z^-1 sum_ab Tr(P A_ab A_ab^*) >=0 .
```
In particular this proof does not require an individual color entry
to be an operator on the neutral physical subspace. At the remote
seam the residual gauge holonomy multiplies the full product by its
unitary representation G(h); the coefficient uses no seam links
and the holonomy integration gives precisely P, by (21).
For N=2n+1 the remote unmarked bond contributes one full positive
T between the two n-step halves; the same trace is
Tr(P T^(1/2) A_ab A_ab^* T^(1/2))/Z since [T,P]=0.
The reflected expressions are identical to the original coherent
path integrals: endpoint M_g factors at central and remote sites
multiply to vF, all ordinary AP Fock trace and gauge projection
retained. These are positive full-Hilbert norm squares with P,
not positivity of spacetime Pfaffian or a positive square-root
gauge kernel. This proves (1) for either parity of N; j<=N/4
ensures the insertion does not touch the remote cut.

Move the whole gauge-invariant bounded contraction to mu_r using
R78, obtaining E_mu <M(X_j-X_0),M(X_-j-X_0)> >= -sp uniformly in j.
We have not assumed reflection positivity of the compressed law.

## 2. Mazur inequality and dyadic strip moment

For Euclidean vectors x,y and p>=2,
```
||x-y||^p <= 2^(p-2) ||M(x)-M(y)||^2.               (2)
```
To verify, put r=||x||, s=||y|| and t=<x,y>/(rs) when rs>0.
The lhs (r²+s²-2rs t)^(p/2) is convex in t in [-1,1];
the rhs 2^(p-2)(r^p+s^p-2 r^(p/2)s^(p/2)t) is affine,
so it suffices to check endpoints. At t=1 use
|r-s|^(p/2)<=|r^(p/2)-s^(p/2)| for p/2>=1; at t=-1 use
(r+s)^(p/2)<=2^(p/2-1)(r^(p/2)+s^(p/2)).
The zero-vector case is immediate.

Apply (2) pointwise in the actual POSITIVE mu_r and then apply (1).
By translation invariance of rectangle norms, writing
D_p(l)=E_mu ||Ad U_rect(1,l)-I||_HS^p,
```
D_p(2j) <= 2^(p-1) D_p(j) + sp.                     (3)
```
For length 1, R84 gives D_p(1)<=C_p beta^-p/2
(the adjoint chord is at most a fixed constant times sqrt of
the fundamental plaquette deficit; interpolate integer moments).
Iteration at dyadic lengths j<=N/4 yields
D_p(2^k)<=C_p (2^k)^(p-1) beta^-p/2 + sp;
polynomial amplification in N of the superpoly error is harmless.
For every non-dyadic l<=N/2, decompose its strip into consecutive
dyadic lengths; the chord of a concatenation is at most the sum
of the chords of the conjugated component loops. L^p Minkowski
and translation invariance (the dyadic powers are distinct) give
```
|| ||Ad U_rect(1,l)-I||_HS ||_p
   <= C_p beta^-1/2 (1+l)^(1-1/p) + sp.             (4)
```
This is not the diffusive high-moment power l^1/2. Only p=2 is
diffusive; the stronger-than-R93 L6 power is 5/6 rather than 6/7.
For l larger than a fixed beta-dependent scale the bounded chord
can be used instead, and no growing noncontractible loop estimate
is needed. The rooted coordinate tree step crosses at most three
straight strips of length <=d(x,e)+O(1) (R93
actual_rectangle_scalar_comparison, at input head above).
Use Minkowski and the bounded chord on edges near periodic cuts:
the same bound (4) holds for rooted edge errors, any fixed p>=2.
For beta large and d near N/2 use the deterministic bounded chord,
which is dominated by the RHS. This retains the actual same-history
moment, not a new random-walk gauge approximation.

## 3. Quantitative refinement of the actual singular-count supplier

Use R93 actual_localized_singular_count.md at input head above,
including its translated chi_j localization, P_s actual low spectral
projector of H=gamma5 D, r(s)=E_mu tr(good P_s)/V, good gate,
Rumin kinetic bound, and same-history Holder with L^3 of chord
squared times L^(3/2) density. We improve precisely its one point:
by (4) the rooted L6 chord on radius L=ceil(C0/t) is
C beta^-1/2 L^(5/6), so its squared L3 moment is
C beta^-1 L^(5/3). The finite-stencil mismatch estimate, before
Young's inequality, becomes
```
r(s) <= Ct^4 + C[(s/t)^2+(Lt)^-2]r(s)
             + C A_t (s r(s))^(2/3),
A_t=beta^-1 t^(-11/3).
```
The exact same normalized partition of unity prevents an extra
volume or window factor. The first two terms in brackets are
absorbed for C0 fixed large and s<=2S<<t. Young (3/2,3) gives
the ensemble, not fieldwise, count
```
r(s)<=C min(s²,t^4+A_t³ s²).                         (5)
```
The Born second remainder and free column bounds in R93 depend
only on (5), Rumin, the bounded all fixed L^p of Y=Delta H0^-1 E_x,
and the traced Born first term O(beta^-1); (4) preserves or improves
all of them. Thus the dyadic bounds, including their t² split,
remain
```
L1 remainder      <=C[S²+t²+A_t³ S+beta^-1/S+beta^-1],
L^(3/2) remainder <=C[S²+t²+A_t² S+beta^-1/S+beta^-1].
```
For L1 choose t=beta^-4/15, A_t=beta^-1/45, S=beta^-7/15:
t²=A_t³ S=beta^-1/S=beta^-8/15.
For L^(3/2) choose t=beta^-9/34, A_t=beta^-1/34,
S=beta^-8/17: t²=A_t² S=beta^-1/S=beta^-9/17.
In both cases t²<<S<<t and gap c/beta<<t,S.
These are different auxiliary comparison cutoffs for the
same q_r at every strict strip mass, not different physical measures.
Hence actual
```
||q_r-s0(m)||_1 <= C beta^-8/15,
||q_r-s0(m)||_(3/2) <= C beta^-9/17.
```
Interpolating L^(3/2) with the original first-resolvent L^p,
p<3, O(beta^-1/2 sqrt(log beta)), gives
Var(q_r)<=C_eps beta^(-35/34+eps), eps>0.
For the strict-strip integral and common R87-refined selected
mass, apply EXACTLY the R92 undivided signed pressure identity
((1+m)q_A)'=(1+m)g, g=hat H_A(0)>=0, and the uniform bounded free
s0' as before; the length O(beta^-1) interval and uniform L1
error beta^-8/15 give a mass-averaged and selected
M_m=sup_k hat C_m(k)<=C beta^7/15.
No arbitrary fixed mass or tuned Ward trajectory follows.
The full squared bare covariance sum at the common selection
is <=C_eps beta^(-287/510+eps); same bound for the squared
mass-averaged centered kernel by Jensen with the uniform variance.
R61 near T=a^-1/2 beta^(-7/60-eta) now has bound
C_F beta^-4eta, eta>0. Physical separated far H3 remains unpaid.
Nothing here asserts a physical many-body transfer gap,
higher source hierarchy, D10, rotation recovery, or a score.
The genuine new input is the central-site reflected chord
moment, not the small exponent improvement alone.
