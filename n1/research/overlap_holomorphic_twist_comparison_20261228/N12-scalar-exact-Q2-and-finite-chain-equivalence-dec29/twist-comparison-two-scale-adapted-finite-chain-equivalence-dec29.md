# Conditional exact two-scale adapted chain equivalence on finite N12 scalar associated grade (Dec29)

The previous N12 results comprise the complete formal first-obstruction matrix (23 classical scalar Hδ basis classes), exact actual rank parity in the same associated grade, explicit all-order formal survivor P(t), and actual exact moving associated cycle P_l→P0 under original First/Product/Scale assumptions. These imply an exact finite chain comparison stronger than rank parity, but weaker than equality of raw coefficient operators or a product-compatible physical BV chain map.

**Theorem.** In the fixed N12 scalar associated complex with the original exact normalized field assumptions, let
 D^f(t)=δ+t Q1bar+t² Q2bar+...,
 D_l=T_l/(−ζ_l), t_l=α_l/ζ_l→0.
The formal operator is a finite polynomial on this grade (positive Q_n lowers h by n), satisfies (D^f)^2=0, and induces d1bar=−D1 in the normalized low product convention. Then for each sufficiently large fixed l there is an explicit-in-bases degree-preserving invertible linear map U_l from the formal finite complex evaluated at t_l to the actual normalized associated physical complex satisfying
  D_l U_l=U_l D^f(t_l),   U_l→Id
in the fixed free relative coordinates. This is a moving, generally noncanonical and not asserted analytic-in-t basis equivalence. It is not a claim that the coefficients of U_l are known through each loop, that literal raw Q_n equal physical raw coefficients, or that U_l is multiplicative.

## Construction

Work at fixed N12 and scalar opposite spin, with grading r. Write A_r for the full raw relative free finite field coordinate space, δ_r:A_r→A_{r+1}. Choose independent fixed tree source vectors e_{r,a} spanning a complement of ker δ_r. Their ordinary tree outputs b_{r+1,a}=δ e_{r,a} span im δ_r. In Hδ(A_r), choose the independent first-source classes f_{r,b} corresponding to the eleven explicit actual normalized product-column witnesses in the exact rank proof. They span a complement of ker D1 on Hδ, since their D1 output rank equals the exact rank. Fix their literal product basis representatives (δ-closed). Each first output c_{r+1,b}=−D1 f_{r,b} is an ordinary δ-closed polynomial; these are independent modulo Bδ in the target. D1²=0. Complete it with the sole remaining H(D1) class P0 at r4, zero elsewhere. Thus the following at each r is a basis of the limiting raw relative field space:
  incoming tree b, incoming first c, residual cohomology P0 (if r4), outgoing first source f, outgoing tree source e.
Independence follows successively modulo δ boundaries and δ-closed subspace, and dimension follows δ rank and exact first source rank saturation. Although the formal b-count h is useful to prove rank, the actual physical basis may mix h; this construction is on the whole fixed r block.

For the formal complex choose f_b(t)=f_b+t w_b, where w_b is any fixed ordinary tree preimage satisfying
 δ w_b=−D1 f_b−Q1bar f_b.
The rhs is δ-exact by formal quantum-product derivation on Hδ, with the specified normalized sign. Consequently D^f(t)f_b(t)/t→−D1 f_b as t→0. The formal adapted list at nonzero sufficiently small t is
  b^f(t)=D^f(t)e,
  c^f(t)=D^f(t)f_b(t)/t,
  P^f(t)=P0+tP1+t²P2 if r4,
  f_b(t), e.
All entries converge to the displayed limiting basis. Hence they form a basis at sufficiently small t. By exact formal square-zero, e maps to b^f, f_b(t) maps to t c^f, and all b^f,c^f,P^f are killed. No evaluation of a divergent formal expansion occurs because h bounds the polynomial. P^f exact closure follows the explicit raw Q1/Q2 completion packet.

For the actual associated physical grade choose e_l→e in the original fixed bounded reduced-field coordinates and f_l→f as actual ordered separated product lists as in the complete normalized first-action matrix proof. They satisfy
 D_l e_l→δe,
 D_l f_l/t_l=−T_l f_l/α_l→−D1 f.
Define the actual adapted list
  b_l=D_l e_l,
  c_l=D_l f_l/t_l,
  P_l if r4,
  f_l,e_l.
The exact moving cycle P_l in the previous proof is associated-grade closed, tends explicit P0, and is nonboundary. All columns converge to the same displayed limiting basis. Thus basis property holds for large l. The exact actual square-zero equations give e_l↦b_l, f_l↦t_l c_l, all b_l,c_l,P_l↦0. All maps preserve the fixed grade r and corresponding physical symmetry assignments; no cross-grade correction is used in this theorem.

Define U_l by matching the formal list evaluated at t_l entrywise to the actual list. Since both basis matrices converge to the same invertible limiting matrix, U_l→Id and is exactly invertible. The differential action in those two bases is identical (1 on tree source to tree boundary, t_l on first source to first boundary, zero otherwise). Therefore D_l U_l=U_l D^f(t_l) exactly. This construction uses actual normalized separated first-source images and the explicit formal/moving survivor, not arbitrary abstract dimension matching.

## Scope and extension

The same argument works on any finite associated scalar grade with the prior exact two-scale rank saturation, chosen matching first-source columns, and matched leading surviving cocycles with exact formal and physical associated lifts. For the formal side one need not evaluate an arbitrary completed series: if an explicit polynomial survivor is not available, take its known leading z0 with D1[z0]=0, choose ordinary δ correction t w so D^f(t)(z0+t w)=O(t²), and use the same finite normalized independent outgoing image columns. Rank saturation makes them span the exact outgoing image for all sufficiently small nonzero t. Solve the residual using a fixed invertible minor of their limiting independent columns, with rational coefficients regular at t=0 after scaling by 1 or t. The correcting source is O(t), yielding a bona fide finite-dimensional rational exact cycle tending z0, evaluable at t_l. The same common limiting adapted basis then applies. The earlier explicit scalar N6 BS, N8 no survivors, N10 both surviving lines (even B²S and odd X0), and N12 P0 proofs provide the required same-grade rank witnesses and actual leading cycles. Small unit/S and scalar B→C grades N0,2,4 are immediate. Therefore the direct list of separate scalar associated grades N≤12 has this basis equivalence under their named common analytic hypotheses. It does not automatically apply to non-scalar blocks or an arbitrary larger cutoff. No claim here of actual U_l having a power series, agreement with the original BV chain map's fixed scheme, multiplicativity, or direct physical Q_n coefficient extraction. A finite basis change can absorb higher same-grade terms without determining their physical marked-source coefficients.

Crucially, even if such near-identity equivalences are constructed on all these individual associated grades, their direct sum is only an associated-graded comparison. The earlier conditional ξ≠0 theorem gives a nonzero exact lower N10→N6 physical filtration extension, with no formal counterpart (all formal Q_n preserve N). Any global filtered comparison preserving those leading cohomology classes must fail to identify the full physical differential with the purely perturbative diagonal theory. Thus this theorem provides a concrete mathematical distinction between exact moving same-grade comparison and genuine physical nonperturbative extension. No score change.
