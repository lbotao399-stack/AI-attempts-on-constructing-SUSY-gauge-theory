# B08.5: linear-degree error for the positive one-sided patch filter

Dec 10 21:42 UTC. Deterministic stability bound on original source
forms; no scoring change. Use the same positive degree-d band
polynomial q from the 21:12 note. This improves its local
approximation error from O(d³/v) to O(d/v) times the physical
anchor approximation error, with a fixed norm-cap cushion.

**Claim.** For Hermitian A and B with ||A||,||B|| <= r < 1,
and any real polynomial q of degree d>=1 nonnegative on [-1,1],

    ||q(A)-q(B)|| <= C(r) d ||q||_{infty,[-1,1]} ||A-B||.

Proof. For C=A,B set S_C=(I-C²)^{1/2} and U_C=C+i S_C. These
are unitaries, and C=(U_C+U_C*)/2. Put a=sqrt(1-r²). The exact
Sylvester equation
    S_A(S_A-S_B)+(S_A-S_B)S_B=B²-A²
has inverse bounded by 1/(2a), by integrating left and right
positive semigroups on [0,infty). Thus ||U_A-U_B||<=
(1+r/a)||A-B||.

The scalar nonnegative Laurent polynomial f(e^{i theta}) =
q(cos theta) factors as |p(e^{i theta})|² for an analytic
polynomial p of degree <=d (scalar Fejer-Riesz). One direct proof:
reciprocal-conjugate roots occur in pairs after clearing negative
powers; nonnegative boundary values imply even multiplicity for
unit-circle zeros, so select one root from each pair and half the
unit-circle zeros, with the positive constant fixed on the
circle. Use the actual Laurent degree if smaller than d; zero
polynomial is immediate. By unitary functional calculus this
gives q(C)=p(U_C)* p(U_C), and ||p||_circle²=||q||_infty.

For any unitaries U,V and R>1, apply the resolvent identity
inside the contour formula for p(U)-p(V). For unit vectors x,y,
Cauchy-Schwarz in the contour angle and spectral calculus give

    |<x,(p(U)-p(V))y>|
       <= [R/(R²-1)] max_{|z|=R}|p(z)| ||U-V||,

since the angle-integrated squared resolvent norm per unit vector
is exactly 1/(R²-1) (normalized angle). The outside-circle
maximum bound max_|z|=R |p(z)|<=R^d||p||_circle follows by
applying the maximum principle to z^d p(1/z) on the inner circle.
Set R=1+1/d; then R^d<=e and R/(R²-1)<=d.
Finally expand the difference of p(U)*p(U) and p(V)*p(V), giving
C(r)=2 e (1+r/a), for example. No commutation between A and B
is assumed.

**Use.** Reserve one fixed scale factor in the physical overlap
norm cap, so the anchor and finite-range approximant share a
fixed cushion r<1. Translate the spectral threshold into those
units. For the 21:12 filter ||q||_infty=O(1/v) and
d=O(v^-1 log(1/eps)), so on each actual original leg W the
additional envelope is at most
    C(r)(d/v)||A-B|| W*W
in Loewner order, plus any genuine source approximation error
if needed. For a contractive polynomial approximation with
operator error Ce^{-c L} on the true Wilson gap, a target
inflation O(eps/v) requires L=O(log(d/eps)), not a change to
the gauge law. B is still used through its actual finite-range
polynomial action, not the unitary dilation as a fictitious
local propagation rule. The result controls variation of the
filter already proven positive; it neither replaces the
diagonal coercivity hypothesis from 20:42 nor proves adverse
marks small in the original conditional law.
