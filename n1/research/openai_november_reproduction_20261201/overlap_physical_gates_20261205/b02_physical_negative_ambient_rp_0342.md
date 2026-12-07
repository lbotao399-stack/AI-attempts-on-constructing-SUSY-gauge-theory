# A physical massless counterexample to all-β ambient overlap gauge reflection positivity

Finite native lattice is spatial 2³, temporal extent 8 with antiperiodic fermion time and periodic gauge field. Wilson donor has M=1, gauge group SU(2), adjoint fermions, and D=(1+X(X†X)^−1/2)/2. The actual smooth positive-type collar is kept. For every sufficiently large finite β the gauge-only link reflection form has a negative vector. This is not the abstract two-half toy and not a negative pointwise fermion mark. It is a negative original Haar-integrated gauge-only Gram in an allowed finite regulator, not a statement about β=4 log N on growing isotropic volume, or the continuum limit.

## Native physical two-history derivative
Label t=0,...,7 with plus slices 0,1,2,3 and link reflection t↦7−t modulo 8. Independent histories a,b specify spatially homogeneous U1(t)=exp(i σ3 u(t)/2), where u(1)=a, u(2)=−a, u(6)=b, u(5)=−b, and u=0 on 0,3,4,7. U2=U3=I and temporal links are I before the seam gauge integral. Choose h sufficiently small. Plaquettes vary continuously from I, so canonical open strict fundamental chord <1/120 and positivity of the given collar hold. At a=b=0, time AP excludes zero of D and of X; positive Pf orientation follows mass continuation or choosing the native AP free orientation.

Spatial 2³ Fourier k_i∈{0,π}. Let s_i=cos k_i=±1 and A=3−Σs_i∈{0,2,4,6}. Charged adjoint ± lines see shifts k_1±u(t), neutral independent. γ1 and γ4 generate complex M2 with multiplicity 2 in 4-spin space; choose γ4=diag(1,−1), γ1=σ1. The physical Wilson matrix at time momentum p=(2j+1)π/8 is x_{j,+}=A−e^(-ip), x_{j,−}=A−e^(ip) at a=b=0; this includes the far AP seam. With X0=diag(x), its first derivatives in the charged + line are i s1 [(e^{i(p_l−p_j)t1}−e^{i(p_l−p_j)t2})/8] γ1 for times (t1,t2)=(1,2) or (6,5). X_ab=0. For Q=X†X, Q_ab=0 too because the site-time perturbations are disjoint. For the charged − line both derivatives change sign, leaving the Hessian invariant. Since log Pf is one half of log det of the full Dirac operator, the combined charged Majorana answer is twice the sum over the 8 reduced M2 blocks.

For Y=√Q, U=Y⁻¹, V=XU, derivative of Y² gives entrywise (Y_i)_{rs}=(Q_i)_{rs}/(y_r+y_s) and (Y_ab)_{rs}=−(Y_aY_b+Y_bY_a)_{rs}/(y_r+y_s). Inverse differentiation gives U_i=−UY_iU and U_ab=UY_aUY_bU+UY_bUY_aU−UY_abU. Hence V_i=X_iU+XU_i and V_ab=X_aU_b+X_bU_a+XU_ab. Put W=(1+V0)⁻¹. The reduced log determinant derivative is tr(W V_ab−W V_a W V_b). AP Fourier phases are exact algebraic expressions using ζ=(√(2+√2)+i√(2−√2))/2 and p_j→ζ^(2j+1). Outward interval replay below bounds the reduced sum in [−0.004086764198351821, −0.004086764198351820]; multiplicities 1,3,3,1 for A=0,2,4,6. Full log Pf mixed derivative is consequently <−0.008173528396703640. Imaginary intervals center at zero, and the analytic log Pf is real.

Writing P(a,b)=Pf(CD) in the native orientation, the boundary-identical history pair H0,Hh has log(P(h,h)P(0,0)/(P(h,0)P(0,h)))=h² ∂a∂b log P(0,0)+o(h²)<0. This gives a strict negative 2×2 principal minor. Fixed-seam reflection symmetry gives P(h,0)=P(0,h). h is chosen first; all four matrices stay invertible. Unlike ±h, these two histories are manifestly distinct half gauge orbits (different internal time plaquette traces). This sign persists by continuity under a much smaller common boundary perturbation.

## Boundary Haar lifts it to true ambient negative gauge RP
Perturb the spatial link configuration on each of the four seam endpoint slices to the same B near identity with only center stabilizer under site gauge transformations. Explicit B: choose x direction links all I; select one y-directed link starting at x-neighbor of a chosen base vertex and set exp(i ε σ1), select one z-directed link starting there and set exp(i ε σ2); all other links I. Two based xy/xz plaquette holonomies do not commute, so any B-covariantly constant site gauge map must be scalar ±I at the base and hence all sites. This remains an arbitrarily small admissible perturbation. The two half histories H0,Hh retain the same B on both boundary slices, identical temporal interior links, and all four fixed-seam Pf signs/minor by continuity.

The gauge-only positive-half inner product has an exact integral kernel on plus and reflected-minus half configurations h_i,h_j: multiply their separate internal Wilson/collar weights (diagonal factors), then integrate the two full seam site-link arrays V0,V1 against product Haar times the true cross Wilson/collar factor and the full AP Pf. No spatial plaquette crosses a link reflection, and a crossing temporal plaquette uses only its two boundary spatial links and the two incident V, so for all four pairs it is the very same seam measure. Normalize seam measure by its strictly positive total. Its β→∞ weak limits are supported at Wilson maximizers, as follows by compactness, strict Wilson action gap away from any maximizer neighborhood, and a positive-measure neighborhood where collar is positive and action arbitrarily near maximum. These maximizers satisfy V(x)B_i(x)=B_i(x)V(x+i) at each cut, giving exactly the two constant ±I arrays independently at either cut. Both central fundamental values act identically in adjoint, leaving the native AP jump unchanged; the four Pfaffians thus converge to their matching fixed-seam values. The simple determinant margin is strict, so the seam-Haar 2×2 matrix stays indefinite for all sufficiently large finite β. Diagonal half action factors and positive normalization preserve this sign.

For each fixed such β, the seam-integrated continuous kernel is separately invariant under half gauge transformations by a seam Haar variable change; choose disjoint invariant neighborhoods of the two half gauge orbits and real nonnegative normalized class-function bumps shrinking to each orbit. Their integrated 2×2 Gram tends to this same matrix. Hence true finite-support gauge-only tests (continuous, or link polynomials by uniform representation-matrix approximation + group average) give negative reflection square. No fixing links as an observable across the cut and no replacement of a native law by a conditioned law is required. The true smooth w may vanish away from its cap; integrand is extended by zero and bounded because D norm ≤1 and root gap is uniform on the admissible support.

## Replay (Python mpmath interval, no finite-difference sign assumption)
```python
from mpmath import iv
from itertools import product
iv.dps=45
sqrt=iv.sqrt
def c(x):return iv.mpc(x.real,-x.imag)
z=iv.mpc(sqrt(2+sqrt(2))/2,sqrt(2-sqrt(2))/2)
Z=[z**(2*j+1) for j in range(8)]
def adj(X): return iv.matrix([[c(X[j,i]) for j in range(X.rows)] for i in range(X.cols)])
def diag(v):return iv.matrix([[v[i] if i==j else 0 for j in range(len(v))]for i in range(len(v))])
def solve(q,y):return iv.matrix([[q[i,j]/(y[i]+y[j]) for j in range(16)] for i in range(16)])
def v(k0,t1,t2):
 return iv.matrix([[(iv.j*k0*(Z[j//2]**t1/Z[i//2]**t1-Z[j//2]**t2/Z[i//2]**t2)/8) if (i+j)%2 else 0 for j in range(16)]for i in range(16)])
total=iv.mpc(0)
for signs in product([1,-1],repeat=3):
 a=3-sum(signs)
 xs=[a-(c(z) if i%2==0 else z) for i,z in enumerate([w for w in Z for j in range(2)])]
 X=diag(xs)
 y=[sqrt((x*c(x)).real) for x in xs]
 U=diag([1/u for u in y])
 Xa=v(signs[0],1,2);Xb=v(signs[0],6,5)
 Qa=adj(X)*Xa+adj(Xa)*X;Qb=adj(X)*Xb+adj(Xb)*X
 Ya=solve(Qa,y);Yb=solve(Qb,y);Yab=solve(-Ya*Yb-Yb*Ya,y)
 Ua=-U*Ya*U;Ub=-U*Yb*U;Uab=U*Ya*U*Yb*U+U*Yb*U*Ya*U-U*Yab*U
 Ma=Xa*U+X*Ua;Mb=Xb*U+X*Ub;Mab=Xa*Ub+Xb*Ua+X*Uab
 W=diag([1/(1+x/u) for x,u in zip(xs,y)])
 K=W*Mab-W*Ma*W*Mb
 val=sum(K[i,i] for i in range(16)); print(signs,val)
 total+=val
print('sum',total,'full',2*total)
```


## Independent audit and grading

An independent direct SVD evaluation of the physical operator on the admissible same-boundary histories found reduced mixed difference \(-0.00408676155\) at step \(7.5\times10^{-4}\), converging to the interval certificate. The independent orientation audit confirmed the two identical spin copies and the two charged adjoint colors, with half the full log determinant giving the factor two in \(\log\operatorname{Pf}\). The reproducible rigorous sign is from the outward interval Sylvester replay, not the finite difference.

The Haar lift was separately checked. Flat boundary links alone would leave a continuous covariantly constant seam holonomy and do not justify a limit to identity. The actual perturbation uses a shared irreducible spatial boundary at each cut. The four maximizers are then central and produce the same native adjoint Pfaffian and AP sign, regardless of their individual limiting weights. The orbit bumps use no temporal link crossing either cut; all observables are finite degree-zero gauge functions within the positive half. This is included in the bounded continuous physical source algebra of existing native time forms. The finite-volume counterexample refutes unrestricted exact joint B02 reflection positivity at all allowed beta. It does **not** determine the negative defect of the original asymptotic physical trajectory \(\beta=4\log N\), and leaves the B02 asymptotic alternative and assessment unchanged. No priority claim is made.
