# Local energy comparison on the literal native half-overlap

This verifies a deterministic actual finite physical source of
MovingObserver Angle(1), including the sharp adjoint chord needed
for its local W bound rather than the coarser constant in the old
global native spectral-gap port. The functions are the literal
native U01 definitions, not an abstract Wilson frame with a
different overlap normalization. No auxiliary history, physical
Hamiltonian gap or positive lower bound for D is assumed.
The native factor-2 reindex bridge is pursued separately by the
ONE-SITE construction lane; this file is an analytic local-energy
rebind and does not claim an independent strict Lean replay. This local comparison alone does not supply the
selected-law tilted moment or the complete U07 theorem.

## 1. Exact sharp adjoint chord on the actual color representation

Use the actual U01 fundamental SU(2) matrix and its color basis

    e_0 = [[0,i],[i,0]], e_1 = [[0,1],[-1,0]],
    e_2 = [[i,0],[0,-i]].

The actual adjColor coefficient of U e_b U* is
-(1/2) Re Tr(e_a U e_b U*), and the native adjoint matrix has
these real coefficients. The basis is skew-Hermitian with
Tr(e_a* e_b)=2 δ_ab. The actual native adjoint_expand theorem
identifies conjugation on each basis element with this complete
color expansion; complex-linear extension therefore identifies
Ad(U) on any complex coefficient vector c exactly with
conjugation on X=Σ_b c_b e_b. Under the Hilbert–Schmidt norm,
||X||_HS²=2 ||c||², with no unspecified color normalization.

Let r=||1-U||_op. Then the exact difference is

    U X U* - X = (U-1) X U* + X (U*-1).

Right multiplication by U* is unitary for the Hilbert–Schmidt
norm, and the mixed operator/HS inequalities follow by summing
squared column (or row) norms. Thus

    ||U X U* - X||_HS <= 2 r ||X||_HS,
    ||Ad(U)-1||_op <= 2 r.

This works on the physical complex color space and its real
subspace; no additional factor arises from the three colors
or from the four spin components. The same sharp estimate is already the original reference
Paper.adjoint_near; use the independent ONE-SITE source bridge
(4076499e2720781c741d9451db1db1b3ae3bd16c, exact source pinned)
via the literal ActualKernelReindex.color_equal and inverse
paperLink to register it in the native physical basis. No second
strict proof of that source bridge is claimed here. The above
HS argument independently checks the color normalization used
in the local-energy re-entry. The older native 4.19
ActualU1AdjointChordU01 global estimate with factor 3 sufficed
for a coarser microscopic Wilson kernel gap, but factor 2 is
needed for the original W<=1/2 bound in MovingObserver.

The collar is literal actual U01 cutoffBump/collar:
for nonzero plaquette gauge weight there exists a fundamental
V with both ||1-V||<1/240 and ||1-U*V||<1/240, by the
nonnegative collar integrand and the SU(2) exact relation
2-Re Tr U=||1-U||². Triangle and unitary invariance give
||1-U||<1/120. Every face of nonzero physical gauge density
has this bound; the closed support uses <=. Thus with
W(x)=30 max{||1-Ad(U_p)|| : a vertex of p lies within four
graph edges of x}, on the original physical support

    0 <= W(x) <= 1/2.

This is a bound on the actual microscopic *Wilson kernel*
comparison potential. It is not a claim of a uniform
physical overlap or Hamiltonian mass gap.

## 2. Actual all-AP Wilson operator and local quadratic form

The actual native finite definitions are exactly

    T_i = shift U i,
    lap_i = 1-(T_i+T_i*)/2,
    diff_i = (T_i-T_i*)/2,
    inc_i = lap_i + gamma_i diff_i,
    H0 = wilsonX U = -1+Σ_i inc_i,
    H = wilsonH U = chir H0,
    L = Σ_i lap_i.

Here gamma_i is the actual native lift of the ordered spin
matrix, and the actual index is Site × Fin4 × Fin3.
The physical shift acts from x+e_i to x by the literal
adjoint color matrix with the actual one-dimensional
antiperiodic sign on that edge. The native shift entry
formula, positive-edge unitary color lift and actual
coordinate advance bijection identify it as a unitary
block shift, including its exact backward adjoint. Hence
its norm is one and the Clifford spin matrices commute
with every shift, with the usual Hermitian involution
and anticommutation identities in the original spin basis.

From unitary T_i, lap_i=(1/2)(1-T_i)* (1-T_i), and
lap_i commutes with diff_i. Its elementary diagonal
identity is inc_i* inc_i=inc_i*+inc_i (use
lap_i²-diff_i²=2lap_i), so the single-direction
terms cancel when expanding H0*H0. Therefore

    H0*H0 = 1+Σ_{i<j}(inc_i*inc_j+inc_j*inc_i).

For each unordered pair set C_ij=(1-T_i)* lap_j (1-T_i),
a positive Gram operator. Expanding the displayed
actual lap/diff definitions and using the Clifford
anticommutation gives the exact cross difference

    inc_i*inc_j+inc_j*inc_i-C_ij
      = (1/2)(1-T_i)*[1-T_i,lap_j] + adjoint
        + gamma_j [lap_i,diff_j]
        + gamma_i [lap_j,diff_i]
        - gamma_i gamma_j [diff_i,diff_j].

The first two terms together have absolute coefficient sum
at most two when expanded in signed unitary-path differences:
[1-T_i,lap_j] is the two commutators with the two half
coefficients of T_j/T_j*, and 1-T_i* has coefficient sum two,
canceled by 1/2, then add its adjoint. Each of the other
three terms has coefficient sum at most one. Thus total
absolute coefficient sum per pair is at most five.
This is the required local, not merely global, error
bound: keep each individual unitary-path commutator.

For each such elementary commutator of two signed shifts,
its two path products (with their actual orientations)
have the same start and endpoint, and differ by the
actual elementary adjoint plaquette at a possibly shifted
vertex (or its unitary-conjugated inverse). For signs
of the AP seams, the two steps exchange distinct axes;
their endpoint phase products agree exactly by the literal
seam proof of DIRECT-PATH-GEOMETRY §3. A possible extra
prefix shift or adjoint changes neither the color norm
nor the equality of the endpoint translations. Hence
the spin-color block of this difference has norm at
most that very adjoint face chord. Both endpoints are
within three steps of a face vertex, and therefore in
the radius-four definition of W. For a vector v the
absolute real quadratic form of one such path type of
coefficient c is at most

    |c| Σ_x ||1-Ad(U_p)|| ( ||v(x)||²+||v(y)||² )/2,

where y is the fixed corresponding translation of x.
No summation over independent endpoints occurs here.
The map x -> y is bijective on the physical torus, also
when its side is small and several path types project
to the same endpoint; each type is counted with its
original coefficient separately. The last expression
is bounded by (|c|/30) Σ_x W(x)||v(x)||².
Summing the five absolute weights per pair and six
pairs gives exactly the local multiplication bound

    H0* H0 >= 1-W.

The actual chir is a Hermitian involution, commutes
with all shifts and anticommutes with gamma_i. Hence
H0* = chir H0 chir (as in the native exact Wilson
frame theorem) and chir commutes with W, so similarly
H0 H0* >= 1-W. Both are genuine physical matrix form
bounds, not bounds on auxiliary mixed Grammatrices.

The actual H0 norm is <=7: after combining the four
unit terms with the original -1 it is 3 minus four
directional hopping maps. Each hopping map is
(1-gamma_i)T_i/2+(1+gamma_i)T_i*/2, the sum on
complementary spin projections of unitary shifts
which commute with the projections; hence it is
unitary and has norm one. This is the actual native
free and interacting normalization, not an arbitrary
norm cap supplied separately.

## 3. The actual native polarity series is the polar overlap

On the actual collar support H0*H0 >=1-W>=1/2.
H=chir H0 is Hermitian, H²=H0*H0, and ||H||<=7.
The actual native signCoeff recurrence is
c_0=1, c_(k+1)=((k+1/2)/(k+1))c_k, and the actual
polarity definition, with no change of scale, is

    polarity(H) = (H/16) Σ_{k>=0} c_k (1-H²/256)^k.

On the finite spectral interval H² in [1/2,49]
this series converges absolutely in matrix operator norm,
since 0<=1-H²/256<=511/512. The scalar binomial identity
Σ_k c_k t^k=(1-t)^(-1/2) for |t|<1 gives
polarity(H)=H(H²)^(-1/2) by finite spectral evaluation.
This identifies the literal native definition, not only
another admissible sign function. In particular put

    S=(H0*H0)^(1/2), X=(H0 H0*)^(1/2),
    Vpol=H0 S^-1.

The actual Vpol is unitary and X=Vpol S Vpol*.
The literal native half-overlap
D=(1+chir polarity(H))/2 is exactly (1+Vpol)/2, hence
normal. Its actual massive sea is m+(1-m)D,
and the input to MovingObserver is this same massless D,
not wilsonH, a compressed inverse, or a different kernel.

Operator monotonicity of the square root on finite
positive matrices gives S,X>=sqrt(1-W)>=1-W;
the second inequality is scalar since W is diagonal
multiplication with 0<=W<=1/2. From direct multiplication,

    4 D S D* = S+X+H0+H0*,
    L = 1+(H0+H0*)/2 = 2 D S D*+1-(S+X)/2.

Use S<=7 and normality of D. This gives the actual
local matrix inequality

    L <= 14 D*D+W.

Finally the physical signed edge energy is exactly

    G(v)^2 = Σ_i ||v-T_i v||² = 2 <v,L v>,

by shift unitarity. Combining proves the literal
MovingObserver inequality

    G(v)^2 <= 28 ||D v||² + 2 Σ_x W(x)||v(x)||²,

on every actual supported physical raw field, with all
AP signs and true color sums. The only inverse used in
this derivation is that of the microscopic Wilson
kernel S, guaranteed by the original collar. It proves
no uniform spectral lower bound for the physical D.

## 4. Binding the original physical observer to its exact variance

For one fixed actual physical raw history, keep every
original wave factor and use the literal one-step
Bands probability weights (the centered first digit
and all remaining convolution/path order labels).
The physical reweighting per step is
L^(3/2) exp(z_j/2), with the actual fitted z_j.
Their product over t<=j<N is exactly
R^(3/2) exp(Σ z_j/2), R=L^(N-t).
The actual raw B_{t,N} is this scalar times the
ordered physical product bar B of normalized path
columns on that same history. This equality follows
by expanding the original finite operator product,
not by independently sampling later histories.
The one-step physical row mass one and column
mass L^-4 in PathMass compose by finite Fubini.
For a physical vector v, the exact product therefore
has the literal representation

    (bar B v)(i) = Σ_{z,π} w_{i,z,π} U_π v(z),
    Σ_{z,π} w_{i,z,π}=1,
    Σ_{i,π} w_{i,z,π}=R^-4.

All π include the actual signed step transports on
that fixed shared draw; their products are unitary.
The frame correction in the auxiliary *occupied*
source never changes this physical S column
(construction MASK/PRIMARY). Thus the variance is
over the original actual path records, irrespective
of whether the root is regular or irregular:

    V_i = Σ_{z,π} w_{i,z,π} ||U_π v(z)-(bar B v)(i)||²,
    ||v||² - ||R² bar B v||² = R⁴ Σ_i V_i.

This follows by expanding the squared norms,
using row sums to cancel the cross term, and
using column sums and unitarity for the first
moment. In particular ||R² bar B||<=1 on all
physical fields, not only regular ones.

At irregular roots, all actual input sites are in
the original enlarged set A, so their total
variance contribution is <=||1_A v||² by the
same column mass. At regular roots use the original
bounded common lift and true raw predictor regular
estimates of History, the signed AP path sorting
and exact R^5 endpoint count of DIRECT-PATH-GEOMETRY,
and the real adjacent exchange comparison for
physical plaquette chords. This gives
C_{J,L}(R² G(v)²+R⁴ delta² ||v||²) for the other
variance sum, as in original Angle(4). The exact
unweighted path bound and its scale coefficient
have thus been identified with the literal actual
physical raw operator, not merely an abstract
positive-weight observer.

On the original low projection E at h=a^(511/512),
the local energy comparison just established
gives the precise G bound in Angle(1) once the
actual rough-set concentration and true raw
history good event are supplied. The admitted
joint tilted source provides the weaker inverse
moment sufficient for the hot trace/concentration
exception probability, but the actual rough local
small-ball bound and true selected physical
common trajectory remain other donor requirements.

The finite uncut Gram Q=(BB*)^{+1/2}B and
P=Q*Q for B=B_{t,N} are precisely the physical
projection onto its full row range, with all
actual wave factors kept in B and no assumed
commutation with D*D. If the good-event
variance gives ||v||²-||R²bar Bv||²<=ε||v||²
for all v=Ev, then the above actual contraction
and B P=B give EPE>=(1-ε)E. For w in ker B,
||Ew||²<=ε||w||² by the norm of E(1-P);
the definition of E gives
||D w||²>=h²(1-ε)||w||². This is the original
physical auxiliary high kinetic floor on the
moving observer only. It is not a floor on a
different fixed-level kernel or an assertion
about a physical Hamiltonian gap. The original
finite geometry, local energy and variance
sources are identified here, while the actual
complete native history binding and all the
other requested analytic limits remain needed.

## Independent finite exact diagnostic

The separate check_native_local_kinetic.py uses the actual
native 2x2 color-basis trace formula with symbolic real
quaternion coefficients and verifies exactly
Ad(U)+Ad(U)^T=2(a²-|v|²)I+4vv^T in that basis.
It then uses small rational unit quaternions on the actual
side-two four-antiperiodic lattice, with 192 lexicographically
ordered site/spin/color slots. It checks all four physical
unitary shifts, Clifford spin commutations, the six exact
cross decompositions and the actual 96 positive plaquette
block identities, including the original strict collar
chord cap on the diagnostic links. All these identities are
checked in exact rational/complex-symbolic arithmetic;
this is a finite diagnostic, not the general analytic
theorem, a spectral numerical inference, or a sampled
physical probability law.
