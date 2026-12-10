# R128: true derivative-sensitive Majorana source moments and local decomposition of the original fermionic Ward breaking

D06 Issue #300 / evidence PR #303; original Wilson–Majorana, Renko6626; native Dot root mathematical author using derivative-resolvent lead of the distinct native Ward reviewer, separate independent review requested; no Codex. Input 85fe1aad3cef516021f3c8bfdd5eda1a0b3ecc09; frozen catalog 496b64b7c802cf87e13431a8b22630ea45a352a2. Same PR53 good-field strict inner subpole, all-AP, beta=4 log N, original signed normalization. Actual original full E14 bare site vector V_nu, not the distinct hard reverse V. Use c0622959cf28b586e86b71bf18abdea4ca146998 (29),(30), 05529a8a27a14f7d99d927dc5f1daac5a51e85f5 (2),(9),(13), R107 lift_mgf_candidate e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4, PR53 original good signed chessboard f2f17d338387bba7ef075c905fcffe116fae9151, and exact original equation (6) of ward_vertex128.md.

**Result.** On actual good fields, every once-derivative dressed propagator has O(sqrt(beta)) operator norm, and each two-derivative sandwiched propagator has O(1), uniformly in volume even at strict negative mass. Restoring the original signed undivided source envelope yields a derivative/chord-sensitive fixed local mark price O(beta^{j−(M+K)/2}) for degree 2j and M literal differentiated fermion rows and K true plaquette chords. The full original fermionic Ward breaking admits an exact decomposition as a fixed-range derivative current plus fixed-range residuals with M+K>=2 per degree-two summand. Thus their literal normalized connected two-mark readings are O(1), instead of paying a bare beta for each fermion inverse. Derivative currents retain finite local O(beta) pair prices and their exact external difference multipliers; no uniform physical momentum-profile estimate or small middle-band norm is proved.

## 1. Actual derivative-resolvent estimate, including the negative inner strip

Put B_i=T_i−I with T_i the full unitary adjoint AP shift (spin scalar), B_i^*=T_i^*−I, W=(1/2)Σ B_i^*B_i, K=(1/2)Σ gamma_i(T_i−T_i^*), K^*=−K. The actual Wilson D=m+W+K. All are finite original site-spin-color matrices; W≥0 for **every** compact link configuration. Good-field estimate ||D^-1||≤C beta on the original joint PR53 positive-orientation good event. For u=D^-1 v, Re<u,Du>=m||u||²+(1/2)Σ||B_i u||² gives
```
 (1/2)Σ||B_i u||² <= ||u|| ||v||+ |m| ||u||² <= C beta ||v||² .
```
The same calculation for D^* (K changes sign) gives both ||B_i D^-1||, ||D^-1 B_i^*|| <= C sqrt(beta). Backward differences B_i^*=-T_i^* B_i give the corresponding bounds with either direction, using only unitaries outside the inverse.

Let D_+=D+c_+/beta with fixed c_+>b+1. Re D_+≥W+(c_+−b)/beta on **every** field, so D_+ is invertible. At u=D_+^-1 B_j^* v use the more informative energy inequality
```
 (1/2)Σ||B_i u||²+(c_+−b)||u||²/beta <= |<B_j u,v>|
                                                       <= ||B_j u|| ||v||.
```
For x=(Σ||B_i u||²)^1/2 the RHS is ≤x||v||, hence x≤2||v|| and ||u||≤C sqrt(beta)||v||. In particular ||B_i D_+^-1 B_j^*||≤2. The actual resolvent identity D^-1 = D_+^-1+(c_+/beta)D^-1 D_+^-1, using the original good-field one-derivative bound, proves
```
 ||B_i D^-1 B_j^*|| <= 2+(c_+/beta)||B_i D^-1|| ||D_+^-1 B_j^*|| <= C.    (1)
```
This does not use a strictly positive bare mass, spectral normality of D, an interpolated Pfaffian sign, or any derivative bound on a path integral. It is an operator bound on the actual original good fields. The complementary bad fields are treated next without dividing Pf.

## 2. The actual signed derivative/chord mark price

Consider a literal even Grassmann monomial with 2j fixed ordered rows (i.e. a fixed degree), each row of bounded Euclidean norm, or a row of the form r B_i (or r B_i^*) with bounded r, and a gauge coefficient bounded by C times a product of K fixed actual fundamental plaquette chords ||1−U_p|| (after finite sums, finite fixed supports, possibly repeated faces). The gauge-dependent r can depend on actual local transports and spin matrices; no differentiability of r is used in this estimate. Let M be the number of designated difference rows (each counted once, not the number of factors hidden in its coefficient). Preserve the actual covariance (CD)^-1=D^-1 C^-1 in Majorana Wick. C^-1 is a fixed bounded unitary charge matrix on spin and commutes with the real spin-scalar shifts; transposes of actual difference operators on color/site are their adjoints. Thus any Wick pairing with zero, one or two designated derivative endpoints is bounded on the original good event by respectively C beta, C sqrt(beta), C, by (1). This holds for arbitrary positions and complex row coefficients with their norms; no absolute signs of the Wick summands are presumed to agree. Sum finitely many pairings of the j pairs. Their combined beta factor is beta^{j−M/2} for **every** pairing, since each designated row appears once. This is the ordinary true finite Gaussian Wick coefficient on the good event with orientation positive.

Integrate there using the original absolute Pfaffian numerator divided by the same original Z; this is dominated by R107 H_sigma. Its genuine fixed chord moments and Hölder give integral of K chords ≤C_K beta^(-K/2), including repeated faces or arbitrarily separated positions. On the common original PR53 bad event the original undivided degree-2j comass bound applies to all row norms (||B_i||≤2) and bounded plaquette coefficients; its total polynomial(beta) loss times exp(−c beta²) is superpolynomial on this calendar. No derivative inverse is used there. Thus the actual normalized absolute reading of this monomial is
```
 O(beta^{j−(M+K)/2})+sp .                                      (2)
```
For fixed finite sums and literal products of marks, add their designated row/chord counts term by term; works even on coincident anchors and on saturation strata. The usual connected subtraction costs at most the product of their one-mark bounds. This is an annealed **fixed-degree mark bound**, not a spectral assumption or factorization of two gauge histories, and not uniform in increasing degree/number of marks. The exact per-mass estimates hold before the approved common average.

## 3. Actual site placement: one explicit divergence plus paid local defect marks

For distinct nu,rho use the exact all-field formula of ward_vertex128.md §5, defining A=A_{nu,rho}, B=B_{nu,rho} from the two oriented plaquette leaves of the original positive rho bond, L=(T_rho^g+T_rho^{g,*}−2)A/4; gauge shifts periodic, fermionic shifts AP. The forward defect is
```
 R_rho^+ = ad(L) T_rho + ad(A)T_rho W_nu − ad(B)T_rho nabla_nu − E_nu,rho,
 R_rho^- = −T_rho^* R_rho^+ T_rho^*,
 R_nu = −Σ_rho(P_rho^- R_rho^+ + P_rho^+ R_rho^-).
```
The original site insertion is V^f_nu(ε)=+lambda^T C {ε,R_nu} lambda/4. We show **without changing R_nu** that its coefficient of ε is a finite-range lattice divergence plus local source monomials satisfying (2) with M+K>=2 per degree-two term.

*The first term is a genuine bond gauge derivative.* Its combined forward and reverse contribution is exactly X_{(x,rho),L}D_W at each bond. Define J_rho^a(x)=lambda^T C X_{(x,rho),a}D_W lambda/2, the actual adjoint color fermionic link current with the unmodified original projectors/sign. Since the derivative has both link endpoints and neither a diagonal nor another hop, its anticommutator with ε gives exactly the endpoint-averaged scalar ε_b=(ε(x)+ε(x+rho))/2. Thus the site density of this part is the scalar backward endpoint average of <J_rho,L>. Apply the exact covariant finite product identity, component by component including Grassmann order (curvature coefficients are even):
```
 <J_rho,L> = −(1/4)<D_rho^g A,D_rho^g J_rho>
                   +(1/4) Delta_rho^- <T_rho^g J_rho,D_rho^g A>,
 D_rho^g=T_rho^g−I.
```
The scalar backward endpoint average commutes with ordinary scalar Delta_rho^-. This explicitly gives a local divergence, plus the first residual.

Indeed J_rho^a at x is a fixed bilinear vector in (lambda_x,(T_rho lambda)_x), with spin factors P_rho^± and color ad(T_a), including the true two ordered block contributions
```
 J_rho^a = (−lambda_x^T C P_rho^- ad(T_a) (T_rho lambda)_x
           +(T_rho lambda)_x^T C P_rho^+ ad(T_a) lambda_x)/2 .
```
Its gauge covariance is at x. Shifting this color current by T_rho^g sends the arguments to (T_rho lambda,T_rho² lambda) at x, with the same spin matrices and color bilinear by equivariance. For that same bilinear map J(u,v), the literal difference is
```
 J(T_rho lambda,T_rho² lambda)−J(lambda,T_rho lambda)
   =J(B_rho lambda,T_rho² lambda)+J(lambda,T_rho B_rho lambda).
```
There is at least one true derivative row in each term. D_rho^g A is bounded by a fixed sum of actual plaquette chords. Consequently each local residual in <D A,D J> has M=1,K=1; the divergence current <T J,D A> has K=1 but need not have a derivative row. Actual AP signs follow both shifted fermionic arguments; no AP continuation of the even color current.

*The second and third terms contain a true derivative row.* For the positive-hop terms ad(A)T_rho W_nu and ad(B)T_rho nabla_nu, use W_nu=B_nu^*B_nu/2 and nabla_nu=(B_nu−B_nu^*)/2. With ε multiplying the output on the left, there is at least one actual right derivative row and one chord coefficient A or B. A finite shift to the left of a difference merely supplies a bounded row factor r. For the reverse contributions T_rho^* R_rho^+ T_rho^*, first move the rightmost T_rho^* across W_nu or nabla_nu:
```
 W_nu T_rho^*=T_rho^* W_nu+[W_nu,T_rho^*],
 nabla_nu T_rho^*=T_rho^* nabla_nu+[nabla_nu,T_rho^*].
```
The commutators are finite sums of actual [T_nu^{±},T_rho^*], each exactly one adjoint plaquette difference times an ordered double shift. If nu=rho zero, otherwise its coefficient is bounded by C times the actual plaquette chord. Multiplying by the original A or B supplies K=2 and no derivative needed; the other terms retain M=1,K=1. All terms remain literal fixed degree-two source polynomials, with bounded spin/projector factors, and actual shifted endpoints.

*The curvature remainder already has K=2.* E_nu,rho and its exact inverse-hop restoration from ward_vertex128 are fixed finite sums with quadratic chord coefficients by its exact identity (5). Thus these local terms satisfy (2) directly.

*Do not erase the commutator with ε in the complete source.* For the remaining finite operator R' after the first actual bond term (all other terms together), use {ε,R'}=2ε R'+[R',ε] identically. The coefficient of 2εR' is exactly the local residual of the two preceding bullets, with its original output anchor. For every nonzero matrix entry of the actual finite-hop R' each monomial has a native ordered transport path of bounded length between its two fermion labels (including differences split into their actual elementary shift terms). The extra ε factor in [R',ε] is ε(y)−ε(x), which telescopes along that path on the original periodic even-profile labels. Assign the resulting finite sum of signed forward/backward ε differences to the corresponding oriented bonds, keeping the same spin/color coefficient and Grassmann order. Summation by parts is exact at the scalar ε level and yields another fixed-range divergence of even gauge-invariant degree-two currents. Their coefficient has at least one chord (possibly two in E); no derivative-on-fermion assertion for these current terms is needed. This retains all actual source endpoint/contact dependence, rather than commuting a varying ε as if constant.

Combining gives the **exact** original local source identity, at all compact fields,
```
 V^f_nu(x) = R^loc_nu(x) + Σ_mu Delta_mu^- J^f_{mu,nu}(x),       (3)
```
where the above finite construction specifies all currents: first actual endpoint-averaged (1/4)<T_rho^g J_rho,D_rho^g A> at its rho bond, and the oriented path-bond currents from [R',ε] with the exact summation-by-parts sign and coefficient 1/4. All local residual summands have degree 2 and M+K≥2; all current summands have degree 2, K≥1 and bounded fixed row support. Statement (3) is **not** a pointwise substitution of a different displacement or a claim R^loc is conserved.

By (2) the literal original normalized connected readings of R^loc with itself at arbitrary two anchors are O(1), overlaps included. The original currents' connected two-mark bound is O(beta), not O(1). A constant source kills the divergence in (3) by periodicity, but its remaining spatially summed correlation is still unpaid. If decomposed terms need real/charge compatibility, project every complete group by the source-compatible fixed linear conjugate/adjoint and actual physical reflection projections, preserving the exact total. For reflected axes the ordinary backward divergence transforms to its negative translated one-bond counterpart (reflection exchanges forward and backward differences); absorb that fixed sign and anchor translation in the projected local bond current, rather than commute reflection with a fixed lower-anchor backward difference. Norm bounds on the derivative/chord row classes are retained since real/transpose partners keep differences at the same original transformed endpoint (commute any other necessary local transports as in the reverse proof). No assumption that a separate forward term is a compatible real mark.

For the actual pure gauge part ward_gauge128 yields residual local pairs O(1) (its cubic sector O(beta^-1)) and derivative currents O(1), so the original full bare V_nu is reduced to such local derivative currents and an actual O(1) fixed-local residual pair. This is an actual source-local moment refinement of R127; no uniform bound on the full normalized spatial Fourier profile, or on the physical middle-band integral with W powers, follows. If using a genuine fixed-width positive reflected-square in the original transfer, the corresponding local bounded-energy norm (all transverse momenta averaged and actual common-pad entries) has the same O(1) residual/O(beta) current square price. Derivative currents' intrinsic entries multiply by the true external 1−exp(−h) (time, signed h orientation) or 1−exp(−ip_mu) (space), not a presumed continuum derivative. Coherent physical low-momentum weight remains the missing positive supplier; in particular an O(1) pair bound in local position is not a W³ hard-window norm. No D06 closure, G, route or score changes.

Finite controls and strict Lean below verify all difference/energy algebra and original current endpoint identities on finite noncommuting link fixtures plus exact finite positive matrix resolvent guards; not formalization of H_sigma or physical cutoff uniformity.
