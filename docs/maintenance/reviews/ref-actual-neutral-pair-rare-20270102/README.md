# Exact two-gluino neutral minor identity and rare square-root bound

This is a stronger marked bound on the literal fixed smooth physical
target for two strength fields or any other fixed degree-two source
whose genuine ordered letters are opposite chirality. It does not
solve the surviving positive local four-letter response; unlike the
previous mass majorant its rare factor comes from the actual vacuum
probability, and the remaining auxiliary ratio need not itself be
rare. No inverse or pointwise division by the vacuum at zeros.

## 1. Actual spin convention and inverse block identity

Use the original unpermuted two-spin slots (0,1) for upper and
(2,3) for lower, at any same site/color; these are the actual complete
canonical pairs, although Paper.pairs reverses the lower ordering in
its Pfaffian enumerator. In the unpermuted order the literal
C_j=s_j J, R_j=J, J=[[0,1],[-1,0]], with s_j=+1 upper, -1 lower,
by Paper.Symmetry.chargeConj and realForm. Retain both signs; the
realForm lower block has plus sign, not the sign of C. Work with
standard Pfaffian ratio p(D)=Pf(CD)/Pf(C)=actual Berezin vacuum
over the fixed massIntegral. Let p_j(D), p_jk(D) denote coefficients
of t_j and t_j t_k in the exact positive local mass polynomial
p(D+t_j P_j+t_k P_k), where P_j is the projection onto its whole
pair. These coefficients are independent of the positive orientation
within a pair. They are nonnegative, as in the paired-compression
proof; p_j=p(D) on the actual index-divisible-by-four support
by the literal one-pair contact and charge identity.

At first use D_e=D+epsilon I with epsilon>0. For actual Regular
fields this is strictly accretive, invertible, preserves the
C-transpose and realForm symmetries, and has p(D_e)>0 by the
strictly accretive homotopy in the preceding local mass packet.
Its inverse G=D_e^-1 satisfies G^T C=C G and R conjugate(G)=G R.
On pairs j and k let G_jj=a I and G_kk=b I. Indeed for any
2x2 matrix H, H^T J=J H forces H scalar; the realForm makes
a,b real. The offdiagonal block X=G_jk obeys J conjugate(X)=X J.
Writing its entries out gives exactly

   X=[[u,v],[-conj(v),conj(u)]],
   det X=|u|²+|v|².

By C-transpose, G_kj^T C_k=C_j X implies
G_kj=C_k^-1 X^T C_j=(s_j/s_k) X*. Here X^T J=J X*.
For opposite chirality s_j/s_k=-1.

For the standard Gaussian with form CD_e and the ordered Grassmann
letters lambda_p lambda_q, the two-letter Berezin ratio is
-( (CD_e)^-1 )_pq = (G C)_pq, since C^-1=-C. This sign follows at
dimension two from the top coefficient and in general the derivative
of the Pfaffian; the multi-letter Wick identity follows by coefficient
comparison for the invertible skew matrix. Let M_pq(D_e) be the
actual oriented top coefficient including the two raw letters,
divided by massIntegral (not by the physical partition). Hence
M_pq(D_e)=p(D_e)(G C)_pq. The upper-left-entry offdiagonal two-column
row of G C is X C_k; its absolute squares sum to |u|²+|v|²
times p(D_e)^2 because C_k is unitary.

The pair mass insertion for j is s_j lambda_(j,1) lambda_(j,2)
in that unpermuted order, so p_j(D_e)=a p(D_e).
The ordered double insertion for j,k carries s_j s_k, and the
4x4 covariance compression G C on the pair-ordered j,k has
diagonal entries a s_j, b s_k in the two skew blocks and
upper off-diagonal 2x2 X C_k. Its Pfaffian is

    a b s_j s_k - det(X C_k) = a b s_j s_k - |u|²-|v|².

Multiplying by s_j s_k=-1 for opposite chirality gives

    p_jk(D_e)=p(D_e)(a b+|u|²+|v|²).
    p(D_e) p_jk(D_e)
      =p_j(D_e) p_k(D_e)
        + |M_(j,1;k,1)(D_e)|²+|M_(j,1;k,2)(D_e)|².         (1)

The same last sum is obtained from the second row of X C_k
by the explicit quaternion form. No physical lower bound on
the singular values of D was used; epsilon is only a proof
regularizer, not a fitted mass.

Every term in (1) is a polynomial in the entries of D_e and
their complex conjugates. Thus epsilon→0 gives exactly the
same identity at the original possibly singular physical D.
Using the actual p_j=p_k=p(D), proved by the one-pair sigma
contact and charge rule, yields

    p(D) (p_jk(D)-p(D))
       = |M_(j,1;k,1)(D)|²+|M_(j,1;k,2)(D)|².              (2)

For comparison, for two distinct SAME-chirality pairs s_j s_k=+1
so the same algebra gives the opposite sign:

    p(D_e) p_jk(D_e)=p_j(D_e)p_k(D_e)
                          -|M_11(D_e)|²-|M_12(D_e)|².

This follows from the same literal 4x4 Pfaffian, not by changing
the definition of a lower-spin pair. After epsilon→0 the
raw cross-pair two-word itself vanishes on the physical support
by quarter charge (its contact C across different pairs is zero).
It follows p_jk=p(D) on p(D)>0, but at vacuum zeros the same-charge
four-word may have support in the allowed nonzero index sector,
so no equality of all coefficients at those zeros is inferred.

In particular every neutral opposite-chirality two-letter
minor is zero on any field where the vacuum Pfaffian is zero,
including accidental zero-pair or topological zeros. This is
strictly stronger than bounding it by a generic absolute
minor envelope. The same conclusion for a complex linear
combination uses the original coefficient sum and appropriate
pair indices. There is no claim that a four-letter source
vanishes at all vacuum zeros.

When p(D)>0 equation (2) implies p_jk>=p. To use a nonnegative
density on the entire support also when p=0, use p_jk>=0
(the already proven compression positivity). Thus
p_jk-p>=0 everywhere.

## 2. True rare estimate with the same vacuum probability

Let w_rel, Z_rel, mu be exactly the fixed smooth physical
scalar/vacuum law in the previous vacuum packet. Let E be any
scalar rare gauge event and h(U) a bounded complex scalar with
the actual gauge reads and renormalization coefficients. Define
the nonnegative local response

    R_jk = (int w_rel [p_jk(D)-p(D)] dHaar)/Z_rel >=0.

For an opposite-chirality raw two-letter pair from j,k,
(2) and Cauchy--Schwarz for w_rel dHaar give

   |expectation(h(U) 1_E lambda_p lambda_q)|
      <= ||h||∞ sqrt(mu(E)) sqrt(R_jk).                      (3)

Indeed integrate sqrt(p(D)) * sqrt(p_jk(D)-p(D)) on E;
the second integral may be enlarged to all fields because
its integrand is nonnegative. The same original Z_rel occurs
in both factors. This remains valid at every zero without
defining an inverse covariance on that set. The local
response R_jk is a single fixed nonnegative four-letter
coefficient minus the vacuum. For two distinct physical
strength fields, each is the finite three-color linear
combination of such raw letters; in opposite spin chiralities
apply (3) to each term with its true pair identity and actual
field-strength factor. For same chirality and distinct sites
the earlier actual sigma selection gives exact zero.
For a general Z-mixed two-strength field sum keep the actual
spin-color expansion and renormalization coefficient. For
same-site opposite chirality the raw covariance equals the
sigma covariance (C has no cross-chirality entry), so this
bound also applies to that raw product.

Combining (3) with the uniform vacuum bound gives an explicit
sqrt(O(|H| log y/Q²)) rare factor for a true deterministic local
bounded-logarithmic hull H, on the matched bare trajectory.
If the unrestricted local response R_jk has a genuine
polylogarithmic bound on that same trajectory, and all actual
multipliers are similarly controlled, the marked rare
contribution decays faster than every inverse power of log y.
This is not a power-y estimate and does not supply the missing
uniform R_jk bound or renormalized a^-dimensions. Importantly,
the remaining R_jk need not carry the rare event; the rare
suppression was gained from the actual vacuum law, not
from an assumed local rare mass majorant.

## 3. Exact finite audit

verify.py independently checks the signed pair-block algebra
for arbitrary rational quaternion entries and both C signs,
plus exact Pfaffian identity (1) on small accretive Cayley
models with actual C/R and singular zero blocks. For the
singular tests it verifies the undivided zero identities,
not a numerical inverse at zero. The diagnostic is not
a certified native proof or a construction grade.

## 4. The remaining positive response is an original physical bilinear correlator

Let j=(x,a,upper), k=(y,b,lower), with a,b physical colors.
Use L_j=s_j lambda_(j,1) lambda_(j,2) as above. One-point
identity p_j=p gives exactly

  B_U((L_j-1)(L_k-1))/massIntegral
       =p_jk(D)-p(D) >=0.

This equality is simply the ordered polynomial expansion
p_jk-p_j-p_k+p; both degree-two pair insertions are even and
commute. It works also at x=y because upper and lower pairs
are different component modes. The actual target centered
chiral bilinear is, by the literal two nonzero C entries per
color and the explicit -6,

  latticeField(x,bilinear upper)=2 sum_(a=1)^3 [L_(x,a,upper)-1],
  latticeField(y,bilinear lower)=2 sum_(b=1)^3 [L_(y,b,lower)-1].

Therefore pointwise, with the SAME massIntegral,

  B_U(latticeField(x,bilinear true) *
       latticeField(y,bilinear false))/massIntegral
    =4 sum_(a,b) [p_(x,a,upper;y,b,lower)(D)-p(D)] >=0.      (4)

Integrating the same nonnegative scalar weight and dividing
by the SAME vacuum yields the exact normalized inequality

   0 <= R_jk <= (1/4) expectation(
          latticeField(x,bilinear true) *
          latticeField(y,bilinear false)).                 (5)

The right hand side is real and nonnegative from (4). Thus
for this neutral two-strength problem there is no need to
solve an independent local auxiliary mass theory: a uniform
bound on the literal *unrenormalized*, opposite-chirality
color-summed physical bilinear two-point would bound all
the necessary pair responses with the explicit factor 1/4.
For a smeared target two-strength word one can apply the
same finite Cauchy--Schwarz across nonnegative absolute
test weights to the right side. A bound only on renormalized
smeared bilinears, however, needs the actual Z matrices,
relative engineering powers and field-strength coefficients;
it does not by itself control the distinct physical
two-strength renormalization. In particular the pointwise
bounded bare curvature factor cannot be replaced by a^2
without a further physical estimate. No fixed-dimensional
UV rare comparison or target convergence is inferred from
(5). This directly identifies a genuine surviving original
physical source whose all-depth control is still required.
