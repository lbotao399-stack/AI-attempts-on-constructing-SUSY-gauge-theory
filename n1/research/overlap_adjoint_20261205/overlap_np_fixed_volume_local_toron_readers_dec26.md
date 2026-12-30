# Finite-volume local density logarithm and harmonic curvature contribution to raw KJ

26 December UTC, independent Dot NP lane. Follow-up to overlap_np_fixed_volume_toron_logarithm_dec26.md and independent audit overlap_np_fixed_volume_toron_logarithm_audit_dec26.md. Fixed finite periodic graph, extents ≥3, even volume and all-axis AP fermions. Actual stripped collar b48862a87ad76d1e70707bb647f582671a73238f, real overlap Pf polynomial measure_and_chiral 1fd51842e3580d4434ec28a75565c891257b1d13. Raw KJ source conventions #946 curvature square 5e5d406f551f0750448c130d11b67620af3e2341; native Algebra 5d6e73239bb2937d3225e85794f27910c7446791. No repo/grade writes. These are genuine finite gauge-integral corrections, not results about the normalized continuum SUSY flux coefficient κ.

## 1. Exact logarithmic correction to the neutral local action density

Let S=Σ_p (1−Tr U_p/2), W=∏w, Z(β)=∫ W Pf e^(-βS), p=(9V−3)/2 and k=9V−9. The prior toron theorem and sharper audit give β^p Z(β)/logβ→C^*>0. It would be invalid simply to differentiate this asymptotic. We now prove the differentiated asymptotic β d(β^p Z)/dβ→C^*, hence

 **β E_β[S] = (9V−3)/2 − 1/logβ + o(1/logβ).**                 (1)

In an isotropic equal-extents torus, translations and signed axis permutations (actual all-axis AP, same collar and real Pf polynomial) identify every unoriented plaquette expectation. Thus each analytic local plaquette density s_p=1−Tr U_p/2 satisfies

 β E[s_p] = (9V−3)/(12V) − 1/(6V logβ) + o(1/logβ).             (2)

For rectangular shapes (1) still gives the common average over directions, not equal expectations for distinct plane types. Local logarithm squared density has the same result up to fixed normalization: on the admitted small plaquette support use F_p=log U_p in iσ units, s_p=.5|F_p|²+O(|F_p|⁴). Since |F_p|⁴≤C S² and E[(βS)²]≤C Z(β/2)/Z(β)=O(1) (elementary sup x²e^-x/2 and prior log asymptotic), β times this difference is O(β^-1), negligible compared with 1/logβ. This is a neutral scalar local gauge curvature density, not an arbitrary renormalized stress trace or chiral highest-curvature-square operator.

Proof of differentiation. The measure outside a fixed flat neighborhood has exponentially small contribution including the β derivative; on compact regular-flat patches fixed transverse Gaussian integration yields β^p Z_patch→finite and β derivative of that scaled expression→0. This last fact follows directly by rescaling normals and the integral of (dim normals/2−quadratic energy)e^(-quadratic energy)=0. Use a finite smooth partition and local coordinates. It suffices to handle a central chart with cutoff one close to the enhanced point.

Let z_*(h) be the exact reduced minimum and T=S(h,z)−S_*(h)≥c||z−z_*||². Include smooth chart weight and cutoff in a_β(h)=β^{k/2}∫ W Pf J_Haar χ_z e^-βT dz. Uniform strict convexity and Taylor with z−z_*=v/√β imply

 a_β(h)=a(h)+O(β^-1/2),   β∂_β a_β(h)=O(β^-1/2)

uniformly for h in the chosen sufficiently small fixed box. Here a(h) is the positive Gaussian prefactor at z_*. Indeed Taylor difference of βT from Q_h(v)=v^T H_z(h)v/2 is bounded by Cβ^-1/2|v|³; both exponents have common lower bound c|v|² where compared, and tails beyond the fixed box after scaling are exponential. The same comparison with (k/2−βT)e^-βT and its Gaussian version yields the derivative estimate because ∫(k/2−Q_h)e^-Q_h=0. Incorporate cutoff varying smoothly in h and z, equal one in a uniform neighborhood of z_*; errors away from that neighborhood are exponential. Therefore replacing a_β by a in β^p Z and its β derivative costs O(β^-1/2 logβ), since multiplying the integrand by |3−βS_*| is bounded by a constant against e^-βS_*/2.

In each maximum-vector sector write h_i=rn, h_j=r(τ_j n+w_j), j≠i, n∈S², τ_j²+|w_j|²≤1. The Jacobian r^11 gives

 β³ J(β)=∫_0^ε dr/r H(βr⁴,r),
 H(t,r)=t³∫ a(r n,r(τ n+w)) exp[-t W_r(n,τ,w)] dΩ dτ dw,
 W_r=r^-4 S_*(r n,r(τ n+w)).

All h derivatives below quartic vanish by S_*≲|h|⁴, so W_r extends smoothly to r=0 by Taylor's integral remainder. Exact commuting valleys imply W_r=0, ∂_w W_r=0 at w=0 for every r. Thus also ∂_r W_r=O(|w|²) uniformly on the fixed domain. The valley bound is W_r≥c|w|². Rescale w by √t to obtain uniform H and ∂_r H bounds for all t≥1; ∂_r brings a term t∂_r W_r bounded by C|√t w|², absorbed by Gaussian moments. For t≤1 the direct bounded-domain integral gives |H|+|∂_r H|=O(t³). Dominated convergence gives smooth H_∞(r)=lim_{t→∞}H(t,r)=∫ a(r,τ,0) π³/√det[(1/2)D_w²W_r(n,τ,0)] dΩ dτ, and ∂_r H→H_∞'(r) at each fixed r. Domain boundary |τ|=1 is measure zero and has uniform Gaussian domination; Hessian lower follows from exact pairs with maximal vector. A smooth h cutoff can be included in a.

Now exact chain rule and radial integration by parts give

 β∂_β ∫_0^ε dr/r H(βr⁴,r)
  = (1/4) H(βε⁴,ε) − (1/4)∫_0^ε ∂_r H(βr⁴,r) dr.

The lower boundary r=0 vanishes by O(t³); the integral is uniformly dominated. Taking β→∞ yields H_∞(0)/4 by the fundamental theorem of calculus. This is exactly the leading log coefficient of the same max sector from the prior audit. Sum the four sectors and all central points, yielding β(β^pZ)'→C^*. Finally β⟨S⟩=p−β(β^pZ)'/(β^pZ) proves (1). No unjustified derivative of a big-O Laplace estimate.

## 2. Leading quartic reduced action and harmonic normal directions

This section proves a stronger raw-field toron effect using the local field-strength matrix, with no perturbative Ward identity assumed. Choose coordinates h for actual holonomies as before, but choose the local h-dependent normal coordinate origin z=0 to be the constant-link configuration U_μ=exp(h_μ/N_μ) after tree fixing. This is a smooth re-centering of any prior product chart. At the identity let d=d_1 on its tree-gauge link tangent space, restricted to a complement to the 12 harmonic directions; injective map, image E equal to the ordinary exact plaquette 2-cochains in the full orthonormal site/plane/color inner product. Let H denote the 18-dimensional harmonic plaquette 2-cochains, constant on all sites (6 planes×3 color). They are orthogonal to E by the periodic sum of differences, regardless of the tree gauge complement.

Use SU2 Lie scale iσ with ||F||²=|F|² and S_p=(1/2)|F_p|²+O(|F_p|⁴). The elementary plaquette log at z=0 has expansion

 F(h,0)=C(h)+O(|h|³),  C_{μν}(h)=[h_μ/N_μ,h_ν/N_ν],

constant on all sites. Tree gauge transformation at z=0 equals identity at h=0 and its first derivative only rotates the quadratic commutator into terms of degree≥3. The differential in z at (0,0) is d, so ∂_z S(h,0)=d^T C(h)+O(|h|³)=O(|h|³) by harmonic orthogonality. Strict local z convexity implies z_*(h)=O(|h|³). Consequently

 F_*(h)=F(h,z_*(h))=C(h)+O(|h|³),
 S_*(h)= (1/2)||C(h)||²+O(|h|⁵).                              (3)

This is the actual quartic term, not merely a comparison by constants. Both sides F_* and C vanish for all commuting h, since the constant links are exactly flat then and strict local convexity makes z_*(h)=0. Hence along h=r(n,τ,w), the difference F_*−C is r³ times a bounded smooth function vanishing at w=0: uniform |F_*−C|≤C r³|w| follows by integrating its w derivative (Taylor quotient extends smoothly at r=0). Use physical holonomy variables A_μ=h_μ/N_μ instead of h if extents unequal. This is an invertible fixed linear transformation and the radial normalization can be taken in the Frobenius ball of A; it merely changes a fixed Jacobian. The quartic model then has exact O(4) in the direction index and SO(3) in color, with prefactor V from summing sites. A symmetric Frobenius-ball cutoff can replace the max-radius chart without changing the log coefficient: their symmetric difference near the central chart is bounded away from all enhanced points, hence regular-flat or nonflat and O(β^-p). Both charts are fixed small neighborhoods.

## 3. Exact leading normalized curvature covariance at fixed N

Write F for the complete vector of plaquette logarithms in a fixed tree gauge, and P_E,P_H for the Euclidean orthogonal projections onto E,H in full site/plane/color coordinates. The finite gauge law satisfies the tensor limit

 **lim_{β→∞} β E[F F^T] = P_E + (1/3) P_H**                 (4)

at the trivial central chart; the same holds across all 16 center charts in the common adjoint root frame. Interpret colored components in fixed tree gauge; gauge-singlet local products can directly use (4) as below. The physical metric is the actual one used in S_p; if a differently normalized curvature variable is used multiply both sides by its exact conversion.

To prove (4), use the same central logarithmic region and prefactors as prior audit. Rescale z−z_*(h)=β^-1/2 ξ and w=y/√(βr⁴). On β^-1/4+δ≤r≤β^-δ, r→0, w→0, and by (3)

 √β F(h,z) → d ξ + C_lin(α,n,y),

where h in physical variables approaches r α⊗n (α_i=1 in maximum sector, α_j=τ_j). Here C_lin is the derivative of the quadratic commutator on the transverse perturbation. It is constant in lattice position. The error in F_* comes with √β r³ |w|=r|y|→0; the z remainder is O((r+β^-1/2||ξ||)||ξ||). Both vanish uniformly on fixed scaled compact subsets. In this region βS→(1/2)||d ξ||²+(1/2)||C_lin||²; cross term zero because E perpendicular H and the reduced decomposition also gives this exact limiting split. The weight tends to its value at central holonomy; fermion Pf strictly positive there. Thus the ξ Gaussian and conditional y Gaussian are independent and centered. Their pushforward covariance on E is d(d^T d)^-1d^T=P_E.

For fixed nonzero α and n, the image of C_lin is the six-dimensional subspace

 H_{α,n}= (α∧α^⊥) ⊗ n^⊥ ⊂ Λ² R⁴ ⊗ R³,

embedded in constant plaquette fields. Indeed each other vector y_j is perpendicular to n, the derivative is proportional to α_μ[n,y_ν]−α_ν[n,y_μ], and multiplication [n,·] is an invertible rotation/scaling of n^⊥. The maximum-vector chart sets y_i=0; α_i≠0 ensures it parametrizes the full 6-dimensional image bijectively (the kernel y_μ∝α_μ is removed). Pushing its density e^{−||C_lin||²/2}dy through this linear map gives the standard Gaussian on H_{α,n}, covariance the orthogonal projector P_{α,n}, independently of its coordinate Jacobian. The single β-normalization in (4) is important; harmonic and exact curvature components both fluctuate at order β^-1/2, despite the holonomy potential itself typically approaching a central point on a logarithmic range of scales.

Dominated convergence for these weighted quadratic moments follows from the same Gaussian bounds in normal and transverse directions, since √β|F|≤C(|ξ|+|y|) on the scaled central chart. For all r and outside the dominant band, use β||F||²≤C βS and x e^-x≤C e^-x/2; the previous bounds at β/2 give O(δ logβ) on the omitted strips and O(1) otherwise in β^p weighted numerator (shift of the split radius by fixed factor does not matter). The regular and nonflat remainder is O(1) in these units, because βS e^-βS≤C e^-βS/2. Thus after dividing by logβ and letting δ→0 the scaled moments exist and the cross term vanishes by centered independence.

The angular averaging of P_{α,n} is invariant under O(4)×SO(3). One can see this without assuming the actual finite graph has O(4): the leading logarithmic coefficient is the same as that of the exactly invariant quartic model (3), with constant Haar and Pf prefactor at h=0 and a symmetric Frobenius ball cutoff in A_μ. Indeed on the dominant logarithmic interval both models share the same transverse Hessian and scaled C_lin; all other pieces are negligible as just shown. The global log angular measure is therefore invariant under independent O(4) rotations of α and SO(3) rotations of n, even for a rectangular torus (A-coordinate Jacobian is a fixed scalar). The average projector is scalar on the two-form/color tensor: O(4) interchanges the two SO(4) self-dual irreps, and SO(3) acts irreducibly on color. Its trace is six in the 18-dimensional H, so the scalar is 1/3. Alternatively uniqueness of rotationally invariant probability on S³ and S² (up to simultaneous sign) gives independent uniform directions, and rank ratios 3/6 and 2/3 multiply to 1/3. This proves (4) in the trivial chart. The same adjoint-root statement holds at every central holonomy through the center cocycle and tree gauge; all physical gauge-invariant raw source products are identical under that change. The trace of (4) equals k+6=9V−3=2p, consistent with the leading action expectation (1).

## 4. Consequence for actual raw curvature-gluino two-point source, and its limit

Consider literal raw gauge-invariant local letters on finite lattice

 K^raw_{+++}(x)=Σ_a F^a_{++}(x) X^a_+(x),
 J^raw_{−dotβ−}(y)=Σ_b F^b_{−−}(y) X^b_dotβ(y),

with the physical curvature projection of #946 (self-dual both) and actual ordered Grassmann slots of the finite source polynomial, converted to the chosen raw convention. Use distinct sites or separated finite lattice smears. A clover is a finite oriented average of nearby plaquette logs transported to the site, with known fixed linear curvature projection. At central adjoint-flat configuration all those transports are identity in the tree-root frame, and their deviations times the small curvature vanish in the scaled limit. On harmonic constant fields the clover has the same value as its declared plaquette normalization. A central gauge change leaves the full local color singlet pair unchanged.

Near the central charts the massless overlap Pf is positive and the finite contraction is smooth. The field-order two-spin normalized contraction tends to the literal free AP contraction Γ_{+dotβ}(x−y) in the same centered/source convention, diagonal in color; for unprojected Grassmann variables this is −(C D_0)^−1 with the phases and any local centered contact removed. At separated sites a pure identity contact does not contribute. Outside central charts one must NOT divide by Pf: the complete two-spin coefficient is a bounded smooth Pf minor, and the two curvature factors are bounded by C S; the same estimate β S e^-βS≤C e^-βS/2 for regular/nonflat remainder makes it negligible after normalized logarithmic division. Thus the limit factorizes into the curvature covariance (4) at each central chart and the free spin contraction.

Let T_+,T_- be the actual linear maps on plaquette 2-forms for selected F_{++},F_{--} (include clover placement). Their values on constant fields are the two fixed opposite highest-weight vectors of the same self-dual representation, with bilinear contraction ⟨T_+,T_-⟩_0≠0 (nonzero invariant alternating/spin-1 pairing in the declared normalization). The extra harmonic part in (4) contributes, compared with the conditional central-fixed h=0 Gaussian which only has P_E,

 Δ[lim β E(K^raw_{+++}(x) J^raw_{−dotβ−}(y))]
    = [3/(3V)] ⟨T_+,T_-⟩_0 Γ_{+dotβ}(x−y).                 (5)

The 3 is adjoint color count; the 1/3 is toron projector average; 1/V is the kernel of projection onto constant site fields. Keep Γ as the actual field-order covariance including its sign, chirality phases and fixed raw normalizations. Do not take a conjugate transpose of this same-duality pair. The ordinary central Gaussian lattice term itself need not vanish at fixed mesh; (5) is its additional harmonic contribution, not a continuum contact cancellation.

There exist separated tests where (5) is nonzero. For literal free overlap D_0(p) at mass one, D_0(p)^−1=1−i γ·sin p/(R+W), W=−1+Σ(1−cos p), R=√(W²+Σ sin²p). Its opposite-chirality block is the nonzero odd vector symbol, with the appropriate fixed C^-1 multiplication and centered identity removal. The native gamma off-diagonal vector matrices span the complex 2×2 space; independent sign reversals of the allowed AP momenta show each chosen spin-component vector that is not identically zero remains nonzero on some momentum. Since each coordinate extent≥3 gives some momentum with sin p≠0, the opposite-chirality entries in the selected basis are not identically zero. The same-site Fourier coefficient vanishes by oddness, so a nonzero coefficient occurs at a distinct site. Thus choose that separation, or linear finite smears. If the source uses an additional flat projection rather than literal raw centered letters, insert its actual free matrix and verify its nonzero opposite-chiral component independently; do not infer from the unprojected formula when the source dictionary differs.

This is an explicit leading weak-coupling difference from fixing the toron at a central background for a real raw curvature-gluino test. It is not yet a 1/logβ subleading coefficient for KJ itself; that coefficient would depend on the regular-flat weighted integral and higher local terms, and may cancel. The scalar action density (1)–(2) has the independently proved nonanalytic correction. In particular neither (5) nor the scalar gauge logarithm determines r,κ or q_−O in the physical continuum algebra. At finite lattice the raw K and J stencils need not satisfy the exact renormalized current Ward action or share its finite operator normalization; only the cutoff-first theorem with marked coefficient control can transfer such a statement. Also the 1/V factor in (5) is precisely an explicit finite-volume harmonic effect, so it cannot be extrapolated to infinite volume by holding all other factors fixed. No actual β~log N limit or perturbative equality is claimed.
