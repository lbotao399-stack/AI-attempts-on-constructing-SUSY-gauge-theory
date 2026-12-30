# Actual rooted predictor on a fixed smooth connection: global Wilson action decreases at its first lattice correction

Research-only complement to the exact local cubic raw-action obstruction 4b68b42f. This is a true global smooth-background calculation, not a weak-rough field pressure theorem. The actual original rooted minimizing frames and normalized chord mean are used, with no radial noise and no active repair on these sufficiently fine smooth samples. Primary U13-original-Theorem8-1-actual-rooted-predictor-cochain-linear-stationary-source-dec30.md §§1–2 derives them from original (8.1)–(8.23), (8.35). Fix original L,J before refining h→0. All constants may depend on that pair and on a fixed C^k-bounded smooth connection. The torus is a fixed physical period, and h and Lh divide its side; no growing-period or dynamic charged law is asserted.

## 1. Exact low Taylor of the actual rooted predictor

Use a smooth SU(2) connection A, covariant derivative D_i, curvature F_ij=∂_i A_j−∂_j A_i+[A_i,A_j]. Write T_h A for its exact oriented fine edge holonomies and T_{Lh} the exact straight coarse holonomies. The root-based actual predictor is Q(U). Let w be the actual centered repeated product box of offsets; its coordinate covariance is E_w d_kd_l=σ_w² δ_kl, σ_w²>0. In the identity linear chart, the original weighted frame first jets sum to zero and the actual bond mean derivative is the weighted sum of the true straight connectors. Rooting adds the actual root frame gradient, so the exact linear derivative is

 Qr a=Q1 a+d'_0ψ(a),    Q1 a=E_w (line-length L sum at offset d).

For the literal ψ of the actual minimizing patch frames, original gauge covariance gives ψ(d0u)=u|roots−Qbox u. No arbitrary gauge fixing enters this identity. Its geometric scalar row is translation invariant and equivariant under the signed coordinate-permutation group, since the full paired path/order set and the centered recentering are transformed together. In edge-midpoint Fourier coordinates the scalar linear response from the link vector has no constant term by reflections. Its degree-one symbol is c iΣ p_i a_i by the independent reflections and coordinate permutations (there is no other rank-two invariant). On a gradient a_i=i p_i u+O(p_i³ u), the exact ψ identity, Qbox=E_w exp(ip·d)=1−σ_w²|p|²/2+O(|p|⁴), gives c=−σ_w²/2. Equivalently for a local polynomial link-potential germ, through its first spatial derivative ψ(a)=−(σ_w²/2) div a, with the divergence in fine units, and no unjustified independent choice of ψ.

For a smooth one-form, apply this finite row to its *integrated edge* coefficients. Compared with the length-L central straight line integral, the weighted offset average has leading difference (L σ_w²/2) h³ ∑_k ∂_k² A_i(x), with all quantities expanded about x; the odd offset moments vanish. The actual rooted correction adds −(L σ_w²/2) h³ ∂_i∑_k∂_k A_k(x). Higher Taylor terms on the true finite row are O(h⁴) if A is C^3. Thus the linearized relative expression is

 Qr(T_h A)_i − (central line)_i
      = (L σ_w²/2) h³ Σ_k ∂_k(∂_k A_i−∂_i A_k)+O(h⁴).        (1)

One can derive this directly by substituting a degree-two polynomial one-form and using the exact row identity plus reflection; no formal nonperiodic Fourier source is needed. The low ψ coefficient comes from the actual frame row, not the independent transverse predictor.

## 2. Nonlinear, gauge-covariant actual smooth expansion

At each true coarse root x take a smooth radial trivialization based at x on the fixed physical neighborhood. Over the entire fixed original determining patch of radius C_{L,J}h, its connection is O(h), and the true dimensional fine links have logarithms O(h²). The actual minimizing frame and chord normalization are smooth analytic at the identity on these complete weak charts (original positive fixed-patch Hessian), hence each nonlinear correction to the finite Qr linear row starts O(h⁴). The exact straight length-L product has the same first jet as its linear line sum, with nonlinear corrections also O(h⁴). In this radial gauge A(x)=0 and ∂F(x)=DF(x). Applying (1) to the true edge integrals, and using that the link holonomy logarithm differs from the integrated local connection first at O(h⁴), proves the covariant relative link result

 log[ Q(T_h A)_i(x) T_{Lh}A_i(x)^{-1} ]
     = (L σ_w²/2) h³ Z_i(x)+ O(h⁴),
 Z_i=Σ_k D_k F_ki.                                                (2)

The order of the product is fixed: both links have the same oriented endpoints and their ratio transforms at the root. Formula (2) is gauge covariant and therefore holds in any actual smooth local frame. The remainder has uniformly bounded C^1 in x after factoring h⁴: take x continuously in any fixed smaller trivializing coordinate chart, use its smoothly x-dependent radial parallel transports and the fixed finite stencil/branch smoothness. With one more derivative of the fixed A, all finite Taylor remainders have the same differentiated estimate; conjugating back through the smooth root frame preserves it. A finite cover gives the same assertion on a nontrivial smooth bundle. No uniform chart statement on arbitrary lattice histories is implied.

Set A^h=A+(σ_w²/2) h² Z, a genuine connection on the same smooth bundle. Its straight coarse link differs from T_{Lh}A by the same leading right ratio (2), by differentiating the actual Wilson line; on a segment of length Lh the parallel transports change its root value Z by O(h), so the integrated correction is (L σ_w²/2)h³ Z+O(h⁴) in C^1. Therefore Q(T_h A) and T_{Lh}A^h differ by covariant C^1 O(h⁴) oriented link ratios.

For the plaquette of these two coarse fields the resultant ratio is O(h⁵), not merely O(h⁴): in any fixed smooth frame the order-h⁴ relative positive edge error and the reverse edge error on the parallel translated edge cancel up to a spatial difference O(h) times its C^1 bound, while their conjugations by nearby smooth links differ from the identity by O(h). Quadratic errors are O(h⁸). Each actual plaquette itself has chord from identity O(h²), so its squared chord discrepancy is O(h⁷), and the O(h^-4) genuine coarse plaquette count gives total error O(h³). This explicitly supplies the spatial cancellation necessary for the next action estimate.

## 3. Global action expansion on the actual exact-edge sample

Use S_h(A)=Σ_{x,i<j}|1-U_{ij}(x;h)|² without the common fundamental 1/2; that factor can be restored to every identity. Around the true center of an ij square, put A into radial gauge locally. The log of its holonomy (up to transport to the center) is

 h² F_ij + (h⁴/24)(D_i²+D_j²)F_ij + O(h⁵).

For completeness, the radial gauge one-form has leading ½ y^kF_ki, next ⅓ y^k y^l D_l F_ki, next ⅛ y^k y^l y^m D_(l D_m) F_ki. Its contour integral has the displayed centered square expansion by the ordinary planar Stokes formula on those polynomials (at the center F and covariant derivatives are in the common frame). On the square plane the entire order-h² edge integral is in the single F_ij direction, so all second Magnus commutators among these lowest edge integrands vanish; higher commutators start O(h⁵). The centered odd spatial term integrates to zero. Planar ordinary curvature versus true F differs first by commutators of the two leading planar connection components, also zero because each is a multiple of F_ij. Thus the center formula is valid for this genuine nonabelian holonomy through degree4. The chord-square differs from log norm squared only O(h⁸).

On a fixed smooth compact torus the translated center samples of a smooth periodic gauge-invariant scalar give its integral with arbitrarily high fixed-order quadrature error for sufficiently many derivatives (periodic Fourier coefficients with summable decay, or repeated finite-difference rule). Applying the center expansion, with bounded smooth derivatives, and covariant integration by parts gives

 S_h(A) = E(A) − (h²/12) T(A)+O(h³),
 E(A)= ∫ Σ_{i<j}|F_ij|²,
 T(A)= ∫ Σ_{i<j}( |D_i F_ij|²+|D_j F_ij|² ).                      (3)

The expression T is the literal directional derivative sum, not the sum over all covariant gradient directions. There is no boundary on the fixed torus; the invariant pairing makes covariant integration by parts legitimate on the same bundle.

The first variation of E in a smooth one-form B is −2∫Σ_j <Σ_i D_i F_ij,B_j>. Thus E(A^h)=E(A)−σ_w² h²||Z||²_2+O(h⁴), and T(A^h)=T(A)+O(h²). Combine (2),(3) and the genuine plaquette error to obtain

 S_{coarse}(Q(T_h A))−S_h(A)
 = −h²[ ((L²−1)/12) T(A)+σ_w² ||Z||²_2 ]+O(h³).                 (4)

On every fixed smooth background for which the bracket is strictly positive, the actual rooted normalized predictor strictly decreases this global raw action for all sufficiently small h. If the bracket vanishes the above expansion decides no higher-order sign. The result includes arbitrary smooth noncommuting curvature and is compatible with the genuine local cubic excess in 4b68b42f: global smooth differential identities, periodic summation and the covariant divergence squared have been used, not an independent local plaquette Jensen correction.

## 4. Remaining physical supplier

Equation (4) is a fixed smooth-scale asymptotic of the actual map, not a uniform multilevel contraction for weak but rough raw fields. In particular the C^1 h⁴ remainder, the covariant integration by parts of smooth Taylor coefficients, and the absence of noise/repair do not hold automatically for the actual charged path law. The original joint positive H-metric quadratic completion is distinct. To transfer this sign to a physically wider RG pressure would require an actual discrete nonlinear remainder controlled by its covariant discrete derivative slack or a same-law signed cubic cancellation, plus true current raw noise, repaired owner and scalar normalization. No such supplier is asserted here. No spectral or charge pressure conclusion, or score.
