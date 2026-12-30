# Actual weak global raw predictor: sharp smoothed slack and Hodge reduce the action loss to higher than first cap order

Research-only continuation of b3d4499a exact signed-cubic/coherent-slack decomposition. Same genuine noise-free weak chart, fixed original L,J with J≥2, complete actual finite predictor and periodic native gauge lattice. Denote δ the global fundamental cap, E the sum of actual half-chord curvature squares, G its true covariant first-difference norm, and S the exact positive coherent slack there. We prove a near-contraction improving the first-order relative error, not an exact raw contraction, multilevel pressure or a statement on noisy/repaired histories. The comparison uses purely finite local rows and actual covariant transports on coarse root lattice.

## 1. Exact flat complete slack row and its low gradient jets

Replace the half-chords in b3d's rectangular pair differences by a general scalar 2-cochain f, with no closed-form restriction; omit color/transport for this identity. Let A f denote the COMPLETE linear array at each coarse root with rows
 - differences f_p−f_q on every true rectangle, p<q, weighted by sqrt(w_d);
 - X_f(d)−X_f(d') on each pair of true offsets d<d', weighted by sqrt(w_d w_d'), where X_f(d) is the sum of the L² same-orientation fine faces of that rectangle.
The pair variance identity and uniform-residue count give the exact flat form
 ||Af||²=||f||²−||Q2 f||²,
 Q2=actual w-weighted rectangle sum (true f2 from original Theorem8.1).
Here fine counting is per native fine coordinate and output counting per coarse coordinate; no extra L factor.

Write fine residue amplitudes in a coarse cell as f_r(y), r a full centered L⁴ residue box. At coarse momentum p=0 the constant fine component is the constant residue vector for each two-form orientation, and A(0) kills it. All other aliases have true Q2 multiplier zero, and their FIRST derivatives of Q2 also zero at p=0: original f2=b_L^J times the two geometric length-L sums, and every nonprincipal alias has a zero of b_L, with J≥2. The derivative of the flat exact matrix identity A* A=I−Q2*Q2 therefore gives, on every low principal derivative and high residue component, orthogonality
 (∂_j A(p) f_principal(p))|_0 perpendicular to ran A(0).
This includes the derivative of the actual principal residue phase exp(ip·r/L); because A(0) applied to that derivative is in its own range, the orthogonality statement follows directly by differentiating the principal-high off-diagonal using the analytic unitary alias basis. More explicitly it is the derivative of <A(p)f_principal(p),A(p)f_high(p)>=−<Q2 f_principal,Q2 f_high>, which is zero since both the value and first derivative of Q2 f_high are zero.

For the literal fine affine test f_{ij}(x)=constant+∑_k x_k ξ_{ij,k}, A produces per cell a finite linear derivative vector for each ξ_{ij,k}. These are exactly the preceding principal low derivative vectors (with physical fine gradient units). Their squared norms and cross pairings can be directly read from true rectangle differences and the offset covariance:
 || derivative array ||² per cell
  = L⁴ Σ_{i<j,k} d_{ij,k}|ξ_{ij,k}|²,
 d_{ij,k}=σ_w² + ((L²−1)/12) 1_{k=i or j}.
Indeed the L² rectangle internal points have variance (L²−1)/12 in each planar direction, pair-difference sum equals L⁴ times that variance; their mixed moments are zero. Offset differences of their sums produce L⁴σ_w² in all four directions with zero mixed moments. Orientations have separate rows. Thus all these nonzero derivative vectors are orthogonal and have the exact indicated lengths. There exists a fixed scalar row matrix C of norm at most1, namely pairing with their normalized derivative vectors, mapping A's affine derivative to the array L² sqrt(d_{ij,k}) ξ_{ij,k}; it kills ran A(0) by the actual alias derivative orthogonality. No analytic division at a harmonic mode is used.

Let b(y)=L^-4 Σ_r f_r(y) be the literal average of cell residues, and define Y b to have rows L sqrt(d_{ij,k})(b(y+e_k)−b(y)). On an affine fine field the derivative of Y b equals the just computed C A derivative, since the coarse derivative is L times the fine derivative. Thus the finite Laurent row R=Y b−C A has zero value at p=0 on ALL residue components, and its first derivative on the constant residue component is zero. For the latter assertion use the principal plane wave and R(0)=0, so the derivative of the residue phase does not change the derivative on constants. Consequently:
 - on the constant-residue part, R is a finite sum of two coarse differences with finite Laurent coefficients;
 - on the complementary residue part, R is a finite sum of one coarse difference with finite Laurent coefficients.
This elementary algebra follows by telescoping monomials from z=(1,1,1,1); if a Laurent polynomial and all first derivatives vanish there, telescope each first-order quotient again, keeping the exact finite signed monomial paths. These statements concern actual finite rows, not an assumed continuum elliptic decomposition.

## 2. Covariant realization and smoothing with finite path errors

Root each fine face in its own coarse cell by a chosen fixed short actual path to that cell's root frame; its transported value is f_r(y), preserving the exact squared norm E. All operations on coarse root arrays use the true straight coarse-length-L transport S'_i, a unitary action on Lie coordinates. Use a fixed order for its finite products.

The actual complete rectangular differences (first part of S) can be replaced by the same Laurent A first rows rooted at a common coarse root using these paths, with total ℓ² row error ≤C_{L,J} δ√E. Indeed each actual surface-peeling transport, first minimizing frame and chosen combined coarse+cell path differ in a single local axial tree gauge by O_{L,J}(δ); all bounded finite occurrences carry one actual B. For the second A rows, C(d)−C(d') differs from X(d)−X(d') by O_{L,J}(δ) times a sum of actual local B norms (finite product expansion), and the same transport comparisons apply. Thus the true fixed-path covariantization A_U obeys
 ||A_U f||≤√S+Cδ√E.                                             (1)
There is no assertion that its exact squared form is the actual nonlinear action. The scalar C row combines only quantities expressed in that same coarse root color frame, hence has the same contraction norm.

Let b=L^-4 Σ_r f_r at each root. Actual local path comparisons and finite cell Poincare imply
 ||f−P0 f||+||∇' f||≤C(G+δ√E),
 where (P0 f)_r=b and ∇'_i=S'_i−I.
For the first term compare transported faces inside a true cell by adjacent true covariant differences; for the second compare the fine-to-fine paths between corresponding residues of neighboring cells of distance L. Every comparison loop is a fixed number of real plaquette swaps, giving the displayed δ√E errors. All sums have bounded incidence. Also ||f||=√E.

For integer r0≥1 define the common smoothing P_{r0}=∏_{i=1}^4 [(2r0+1)^−1 Σ_{m=−r0}^{r0}(S'_i)^m] in a fixed order, applied identically to all residue and row coordinates. It is a contraction and preserves the pointwise sup of b as well. For any fixed row path operator, its commutator with P_{r0} has ℓ² norm ≤C_{L,J}(1+r0)^K δ: commute the two true paths by adjacent exchanges; each coarse plaquette is a fixed rectangle of actual fine faces and is O_L(δ), and the exchange count is polynomial in total word lengths. Summing positive averaging weights adds no length count beyond that polynomial. The same estimate applies to interchanging any finite factored Laurent identity with its covariantization (only path reorder differences), and to commuting the smoothing with coarse differences. There is no use of a gauge-fixed smooth small potential on a growing patch. On a finite period the same lifted words may wind, but all comparisons have the same actual displacement in the lift and the same fundamental periodic seam.

Exact telescoping along one direction gives
 (S'_i−I)(2r0+1)^−1 Σ_{m=−r0}^{r0}(S'_i)^m
   = [(S'_i)^(r0+1)−(S'_i)^(-r0)]/(2r0+1).
Move this one-direction smoother next to its difference with the preceding polynomial commutator bound. It follows that
 ||∇' P_{r0} h||≤C(1+r0)^−1||h||+C_{r0}δ||h||,
 ||∇'^2 P_{r0} b||≤C(1+r0)^−1||∇'b||+C_{r0}δ||b||.
In the second line commute one difference through the smoothing onto b before using the first; all finitely many extra path errors have polynomial C_{r0}. These are actual unitary-shift inequalities, not a low Fourier support assumption.

Set b_s=P_{r0}b. Apply the finite row factorization of R to the smoothed constant and complementary residue parts, covariantized in fixed paths. The two difference and one difference estimates just proved yield
 ||Y_U b_s−C A_U P_{r0}f||≤ C(1+r0)^−1 G+C_{r0}δ√E.
Commuting the fixed row A_U with the same smoothing and using its contraction on the output complete rows, C's norm≤1 and (1), proves
 ||Y_U b_s||≤√S+C(1+r0)^−1 G+C_{r0}δ√E.                        (2)
By b3d's genuine G²≤C(S+δ²E), for every ε>0 choose r0 a polynomial in ε^-1 sufficiently large (fixed before δ). Squaring (2) and using Young on the δ√E term gives
 ||Y_U b_s||² = L² Σ_{y,ij,k}d_{ij,k}|(S'_k−I)b_s,ij|²
           ≤ (1+ε) S + C_ε δ² E.                                (3)
Here and below C_ε≤C ε^-K for some fixed finite exponent K (all original rows fixed, path exchange counts polynomial in r0, finitely many Young factors). This is a sharp *smoothed* slack receiver; it does not claim the same high-frequency coefficient on raw curvature.

## 3. Actual coarse covariant Hodge and exact signed cubic transfer

The true straight coarse transport has plaquette holonomy the L×L fine rectangle. Its half-chord B'_{ij}(y) equals L² b_s,ij(y) plus a root-covariant error of ℓ² norm ≤C_{r0}(G+δ√E), since finite surface comparison replaces each fine face by the local cell average and subsequent coarse smoothing changes it by at most C_{r0}||∇' b|| plus the same path errors. Both B' and b_s have sup ≤C_L δ. Also ||b_s||≤L^-2√E and ||∇'b_s||≤C_{r0}(G+δ√E), by the true unitary bounds and preceding comparison.

Apply the exact covariant discrete Hodge identity (a5b7463) on this coarse root lattice to the arbitrary 2-form b_s, not assuming it is a new coarse curvature. With D'_i=S'_i−I and exterior creation c_j, deletion a_i,
 ||d'b_s||²+||d'^* b_s||²=||∇' b_s||²+
     <b_s,Σ_{i≠j}c_j a_i [D'_j,D_i'^*] b_s>.
The actual commutator of a forward j and backward i covariant step has first adjoint Lie action +ad(B'_{ij}) followed by its two-edge displacement (plaquette based at the backward adjacent corner, compared in the root frame). This sign can be checked by the true relation S'_i S'_j=Ad(U'_{ij}) S'_j S'_i and multiplication by S_i'^−1, or its first skew jet [∇_j,−∇_i]=ad F_ij. Replace its neighboring curvature at the base and the displaced b_s by their root values: the difference is bounded using the preceding ℓ² comparisons and the sup O_Lδ, yielding total scalar error C_{r0}(δ√E G+δ²E). The leading contraction, with B' replaced by L² b_s, is exactly
 Σ_{i≠j,k}<b_s,jk,[L² b_s,ij,b_s,ik]>
   = 2 L² Σ_{i<j,k}<b_s,ij,[b_s,ki,b_s,kj]>
by the exterior signs, Lie invariant inner product and antisymmetry. This is the actual quaternion bracket convention of b3d; no adjoint norm conversion enters this algebra. Thus if T is b3d's local cubic,
 ||∇'b_s||²+2L²Σ_y T(b_s(y))
    ≥ −C_{r0}(δ√E G+δ²E).                                      (4)
Only positivity of the Hodge left side is used; no small divergence/Bianchi error is required for this smoothed arbitrary form.

Finally compare L⁴ Σ_y T(b_s) with Σ_x T(B(x)): compare true within-cell transports to their cell average, and b_s to b via its finite coarse shift differences. Their norms and sup give the same cubic Lipschitz error C_{r0}(δ√E G+δ²E). This also holds for the neighboring B' estimates, all sums over these true local comparisons with polynomial stencil sizes. Multiply (4) by σ_w² L²; since every d_{ij,k}≥σ_w², (3) implies
 2σ_w² Σ_x T(B(x))
    ≥ −(1+ε)S − C_εδ²E − C_{r0}δ√E G.
Use b3d's G control and another Young factor ε to pay the last term. After changing ε by a fixed factor,
 S+2σ_w²Σ_x T(B(x)) ≥ −ε S − C_ε δ²E.                           (5)

## 4. Genuine uniform higher-order relative loss, and its limits

Combine (5) with b3d's exact nonlinear error estimate, choosing its arbitrary Young fraction comparable to ε. It follows that
 S_f−S_c ≥ −C ε S−C_εδ² E.
The other crude consequence of b3d, using |Σ T(B)|≤CδE and a fixed Young fraction, is
 S_f−S_c ≥ (1/2) S−Cδ E.
If S≥2CδE this is already nonnegative. Otherwise the first inequality gives
 S_c−S_f ≤ C ε δ E+C_ε δ² E.
All constants are fixed by L,J and the original ordinary finite stencil, and C_ε grows at most polynomially in ε^-1 as verified above. In particular for some fixed α>0 (take α as the reciprocal of one plus a sufficiently large such exponent) and C<∞, sufficiently small δ gives the genuine deterministic global bound

 S_c ≤ S_f + C δ^(1+α) E.

Equivalently a uniform o(δ) first-order relative loss is proved on these complete weak noise-free native fields. This uses the actual positive coherent slack and an actual finite row low-symbol comparison, not simply continuum smooth fields or a sign assumption on the cubic. The strict local cubic violation of4b68 remains possible. The exponent is not optimized; this is not an Oδ² estimate or exact contraction, and constants need not be uniform in L,J. In particular it does not by itself give a useful accumulated all-depth product at the original weak thresholds, or the exponential charged action coefficient. Actual radial noise, active repair/boundary ownership, localization of these global sums, and same-law normalized marked pressure remain indispensable independent inputs. No score.
