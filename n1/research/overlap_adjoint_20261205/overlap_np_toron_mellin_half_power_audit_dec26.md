# Independent Mellin audit and an actually nonzero finite-volume half-power

December 27, 2026. Audit parent overlap_np_toron_mellin_all_orders_dec26.md. Same fixed finite even-volume all-axis AP adjoint overlap SU2, trivial center background, smooth collar times actual signed source polynomial. Companions overlap_np_fixed_volume_toron_logarithm_audit_dec26.md and overlap_np_toron_neutral_fierz_ward_bridge_dec26.md. Verdict conditional ACCEPT all-order pole theorem. New result below gives actual nonzero half-power coefficient of a specified smooth, center-even nonlocal holonomy observable on equal-extent fixed graph. No claim for local κ, continuum, or other ratios.

## 1. Mellin proof audit

Tree gauge, regular Morse-Bott Gaussian and central normal coordinates as previously checked. Let k=9V−9, p=k/2+3. At a central point the smooth S_*(h) is comparable to the quartic commuting potential, so its Taylor terms of degree<4 vanish and Q(r,ω)=S_*(rω)/r⁴ extends smoothly to signed r (Taylor integral remainder). Its zero locus for all small r, including r=0, is exactly the smooth rank-one commuting locus L=(S³×S²)/± inside S¹¹, codimension6. Comparability fixes positive transverse angular Hessian uniformly on L. Use a fixed small tubular neighborhood of L, positive lower Q elsewhere, and compact angular charts. No singularity of source amplitudes arises at fermion zero modes: the actual finite Pfaffian and centered finite Pfaffian minors are polynomials of the smooth admitted overlap, not inverses, and collar is smoothly extended by zero. Their sign is immaterial for Taylor/Mellin estimates.

Parametrized normal Morse lemma via positive square root of the Taylor integral Hessian gives exact S=S_*(h)+|y|² with smooth Jacobian on nested central compact patches. Smooth partition cutoffs may be extended by zero after shrinking; outer complements are either regular flat or gapped. Extend amplitudes by zero in y and integrate over all R^k; odd monomials integrate to zero even for a non-even amplitude since it is its Taylor monomials being integrated against the full Gaussian. Taylor through degree 2M−1 gives uniform O(β^−k/2−M) remainder with any fixed number of h derivatives (use more smooth derivatives). The remaining e^-βS_* integral is O(β^-3 logβ) using absolute bound. Increasing M controls any order; no need analyticity.

Away from angular L, Mellin transform in β gives Γ(s)∫r^{11−4s}Q(r,ω)^−s c_m(rω)χ dr dω. Smooth extension in signed r and antipodal-paired partition imply angular-integrated amplitude even in r exactly: Q(−r,ω)=Q(r,−ω) and c_m has same identity without any physical parity assumption. Thus only r powers 2j. Each Taylor cutoff term yields pole 12+2j−4s=0, i.e. s=3+j/2, simple. On a finite vertical strip, derivatives of Q^−s contribute polynomial growth in Im s (Q positive real bounded above/below); subtract sufficient Taylor order to continue and bound remainder absolutely. Gamma exponential decay beats all polynomial growth.

Near L use paired antipodal angular charts ω^−(u,w)=−ω^+(u,w), with Q=|v|² exact by smooth parameter-dependent positive square root of Hessian integral on angular normal. Choose this construction equivariantly between the paired charts (Q^−(r)=Q^+(−r)). After pullback and adding paired smooth cutoff densities supported strictly inside charts, the combined amplitude is smooth and even in signed r. Smooth extension by zero of the compactly supported chart amplitude is legitimate on a common slightly larger v domain; any uncovered complement belongs in positive-Q angular patch. Average over polar v=tθ, θ∈S5: smooth in signed t and even independently of r. The result is exactly

  ∫ r^{11} t^5 e^−β r⁴t² f(r,t) dr dt.

The t polar Jacobian is t^5, so even t^2ℓ terms yield poles 6+2ℓ−2s=0, i.e. s=3+ℓ. r poles as above. Tensor product of Taylor-subtraction operators in r and t (including intersection term) leaves a remainder bounded by arbitrarily high separate powers of r and t. For example apply (1−T_r)(1−T_t) to the smooth f; the double integral form of Taylor remainder supplies the product power bound, not just min of two powers. One-variable cutoff Mellin pieces have their listed simple poles and polynomial growth on finite strips; overlap term at most double. Therefore poles only at half-step lattice, double only at integers. Contour shift by any nonpole right line gives bounded remainder after Gamma decay, and no log powers beyond one. Multiply normal β^-k/2−m, m integer, so total β^-p−j/2 with b_j=0 for j odd. Regular-flat patch adds integer powers only. This proves all-order Poincaré-log expansion; coefficients possibly zero. It is compatible with leading b0(empty)>0. A ratio may mix recursively inverse logs after dividing a leading log term; cannot infer an ordinary integer-loop expansion from cancellation of that leading factor.

## 2. An actual center-even and lattice-symmetric source with nonzero half-power

Take an equal-extent periodic graph N×N×N×N with even N≥4, all-axis AP. Define the smooth gauge-invariant observable

  O(U)=V^-1 Σ_base x Σ_{µ=1}^4 [1−(Tr H_µ(x))²/4],

where H_µ(x) is the fundamental straight noncontractible loop based at x. This is analytic in the compact fundamental link matrices, gauge invariant, center-even (multiplying any holonomy by −I has no effect), translation symmetric by averaging, reflection/permutation symmetric on equal extents (trace of inverse equals trace). It is not local in infinite volume and not a local Q-action reader. Put A=W Pf × O, with actual positive density. At each enhanced flat point H_µ=±I, O=0. In base-holonomy logs h_µ=iσ·h_µ^vec (abbreviate Euclidean norm |h|²=Σ|h_µ|²), the reduced normal minimizer has the same first-order linear tangent as constant links. Therefore each based loop has first-order holonomy log h_µ (up to its transported center sign), independent of base at this flat order; O on reduced curve has Taylor leading |h|². For fixed root loop this is exactly Σ sin²|h_µ|, and averaging does not change the quadratic jet. Other normal components of O may be nonzero at quadratic order in y; they only enter the β^-1 and higher normal Gaussian terms. The leading central reduced smooth amplitude after the m=0 normal Gaussian integration is

  c_0(h)=α |h|²+O(|h|³),   α=π^{k/2}×(positive Haar/Pf/collar density at center in Morse coordinates)>0.

For unequal extents the quartic has unequal positive weights; the existence claim below is restricted to equal extents. By previous exact quartic proof,

  P4(h)=c Σ_{µ<ν}|h_µ×h_ν|²,    c=2V/N⁴>0

in h=iσ·vector convention. This is c=2 for equal extents, but keep c to track scaling.

### Only the quadratic amplitude and quartic action affect a_1(O)

At half-pole s=7/2, in positive angular patch Mellin residue uses coefficient of r² in c_0(rω) Q(r,ω)^−s, and lower c_0 powers vanish. It is therefore determined solely by α|h|² and Q(0,ω)=P4(ω), without higher action/source/Jacobian jets. In near-L patch the angular normal Morse coordinate depends smoothly on r, but again after writing c_0(rω)=r²(α+O(r)) its r² coefficient uses exactly the r=0 angular coordinate and Jacobian from P4. The t-Mellin family has poles only at integers, so s=7/2 is simple and no log. The normal m≥1 pieces cannot contribute to total half-index1 since their first Mellin exponent is at least3 and m≥1. Regular source patches add integer powers only. Consequently a_1(O) is equal to the central sum of the same coefficient in the pure homogeneous quartic model with amplitude α|h|² and arbitrary smooth cutoff equal one near the origin. This is an equality of meromorphic residues (after the angular Morse transformation), not an assumption that additive high-order Taylor errors vanish uniformly through valleys.

### Singular-value reduction (actual Jacobian exponent)

Write h as a real 3×4 matrix with four color vectors as columns. Squared singular values x≥y≥z≥0 obey |h|²=x+y+z, Σ|h_µ×h_ν|²=xy+xz+yz (second elementary symmetric polynomial of hh^T, via sum of squared 2×2 minors). The pushforward of Lebesgue measure to ordered squared singular values, after integrating compact orthogonal angles, is positive constant C_sv times

  (x−y)(x−z)(y−z) dx dy dz.

Derivation: H=U[diag σ,0] V^T. For each i<j≤3, tangent off-diagonal (δH_ij,δH_ji) from left/right infinitesimal rotation has determinant ±(σ_i²−σ_j²). Rotations mixing i with the fourth right basis vector contribute σ_i each. Diagonal dσ_i independent. Thus Jacobian for positive distinct singular values is ∏σ_i ∏_{i<j}|σ_i²−σ_j²| ∏dσ_i times compact-group angle measure. Under λ_i=σ_i², σ_i dσ_i=(1/2)dλ_i, giving exponent zero on each λ_i, exactly as displayed. Loci of repeated or zero singular values negligible for this change of variables. Ordered domain absorbs discrete permutations in the constant; no extra powers of λ.

Choose smooth cutoff χ(u) equal1 near u=0 and compact support in u≤ε² (or use χ(u/ε²)), depending only on largest squared singular value before scaling. This is smooth near origin since constant there, and smooth near the regular rank-one locus elsewhere because top singular value is simple. It may fail smoothness at repeated top singular values in its outer transition annulus; that set is bounded away from all rank-one configurations and from origin, hence P4≥positive constant. Modify cutoff smoothly there without affecting any power/log asymptotic (exponential error). Thus it is a valid local model cutoff; alternatively any smooth radial cutoff agreeing near zero changes the result only by regular-flat integer Laplace terms.

Scale squared singular values by (cβ)^−1/2, using x,y,z for the rescaled variables. Differential times Vandermonde contributes (cβ)^−3, trace insertion contributes (cβ)^−1/2. Thus the homogeneous integral is

  α C_sv (cβ)^−7/2 ∫_{x≥y≥z≥0}
       χ(x/√(cβ)) (x+y+z)(x−y)(x−z)(y−z) e^{−(xy+xz+yz)}
       dx dy dz.

Set y=a/x, z=b/x for x>0. Ordered domain 0≤b≤a≤x², dy dz=x^-2 da db. Vandermonde times trace times dy dz equals

  (a−b)(1+(a+b)/x²)(1−a/x²)(1−b/x²) da db.

The exponent is −a−b−ab/x². Define

  F(x)=∫_{0≤b≤a≤x²}(a−b)e^−(a+b) e^−ab/x²
                  (1+(a+b)/x²)(1−a/x²)(1−b/x²) da db.

For A=a/x², B=b/x² in [0,1], the polynomial product is 1−A²(1−B)−B²(1−A)−AB ≤1, nonnegative. Thus

  0≤F(x)<c0=∫_{a≥b≥0}(a−b)e^−(a+b) da db=1/2

for every finite x>0 (either omitted tail or strict integrand gives strict inequality). At large x, deficit c0−F(x)=O(x^-2): use 1−e^-ab/x²≤ab/x², polynomial defect ≤A²+B²+AB=O((a+b)²/x⁴) on domain, and omitted a>x² exponentially small; all moments with e^−(a+b) integrable. At small x deficit bounded by c0. Consequently

  C_def=∫_0^∞(c0−F(x)) dx ∈ (0,∞).

For smooth compact χ equal1 near0, dominated convergence then gives

  ∫_0^∞ χ(x/√(cβ)) F(x) dx
   = c0 √(cβ) ∫_0^∞ χ(u)du − C_def + o(1).

The first term is integer regular order (cβ)^−3; the second produces genuine negative half-power (cβ)^−7/2. Multiplying by α C_sv and β^-k/2, the half-index1 coefficient from each central chart is

  a_1^center(O)=−α C_sv c^−7/2 C_def <0.

All central points have positive α and the same quartic after transported center coordinate, so their contributions add strictly negatively. No angular-sector cancellation occurs; singular-value reduction integrated the entire angular space directly. Regular-flat and gapped patches cannot supply any opposing half-power. Thus a_1(O)<0 on the actual finite gauge law, not merely permitted by pole counting. No half-log because index1 odd.

## 3. Normalized expectation: explicit noncancellation at its own half-power order

The actual numerator for O has b0(O)=0 because of quadratic vanishing at central h=0 (no r pole at3, t pole at3 at most simple). It has a0^O>0 because a positive regular-flat patch inside central Pf-positive neighborhood has O>0; the regular Gaussian leading coefficient is positive, and central vanishing makes no log. The expansion gives

  I_O=β^-p[a0^O+a1^O β^-1/2+O(β^-1 logβ)],     a1^O<0,
  Z=β^-p[b0 logβ+a0^Z+a1^Z β^-1/2+O(β^-1 logβ)],  b0>0.

The vacuum half coefficient a1^Z is not computed and need not vanish. Write D0(β)=b0 logβ+a0^Z. Then explicitly

  <O>−a0^O/D0
    = β^-1/2 [a1^O/D0 − a0^O a1^Z/D0²] + O(β^-1) up to fixed log factors,
  lim_{β→∞} β^1/2 logβ [<O>−a0^O/(b0 logβ+a0^Z)] = a1^O/b0 <0.

The denominator's half coefficient appears only at β^-1/2/log² and cannot cancel the leading β^-1/2/log coefficient. One needs subtract the exact leading rational log expression, not merely its first 1/log term, since higher inverse logs dominate any power. This is an explicit symmetry-respecting **nonlocal** gauge observable with actual fractional-in-g² asymptotic in the fixed-volume gauge integral. It is not the raw local KS ratio, whose protected cancellation and possible later half coefficients require separate analysis, and no conclusion about physical continuum κ or higher/multiloop flat term follows.

## 4. Interpretation of symmetry

Antipodal r pairing forces no quarter-step powers, and t parity confines logarithms to integer powers, for every admitted smooth source. Gauge, center, hypercubic, reflection and translation symmetry do not eliminate all odd β^-1/2 powers: O above obeys all and a1≠0. Extra local-field/BRST/supersymmetry or operator-specific identities could still cancel a half coefficient in a local normalized ratio. Fixed finite AP regulator has no constant SUSY spinor; continuum restoration and cutoff-uniform control remain separate. No grade or repository write.

For the particular protected centered local neutral discrepancy F=O(S) established in overlap_np_toron_neutral_fierz_ward_bridge_dec26.md, the numerator's a0=b0=a1=b1=0 also follows structurally from Mellin: the m=0 reduced density is O(S_*(h))=O(r^4), so r Taylor powers 0 and 2 vanish. Its amplitude vanishes at angular Q=0 and on regular flat sets, removing the simple t-pole at s=3. Normal m≥1 terms start total index j≥2. Thus its first possible terms are β^-p−1 with possible log; the demonstrated nonlocal O half coefficient at index1 is not a counterexample to that protected ratio. No symmetry proof for absence of its later index3 half coefficient is supplied.
