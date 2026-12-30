# Independent audit of matched subleading toron K–S coefficient

26 December UTC. Read latest root/947_breaking_local memo overlap_np_fixed_volume_toron_local_KS_dec26.md §§1–6, together with overlap_np_fixed_volume_local_toron_readers_dec26.md and previous fixed-N log audit. ACCEPT with precise choice of matching cutoff and raw normalization below. No GitHub or score writes. This is fixed finite N, no renormalized current or continuum claim.

## 1. Leading raw K–S normalization

Insertions (1)–(3), blob 580320f6fd4bbbce6466c0472710532b7ed59b82, uses T_a=−iσ_a/2; the other note uses t_a=+iσ_a/2. The sign reverses the curvature component at both endpoints, so cancels in their product. Relative to iσ orthonormal units of my previous F F covariance, each T/t component is a factor ±2, their product a factor four. With g=2/√β at both raw letters, the product F_T/g F_T/g contributes β/4, cancelling that factor four. Thus the normalized harmonic covariance per site is P_H/(3V), with three colors and six planes as before. The actual f± coefficients A=(0,1,i,−i,1,0), B=(0,1,−i,i,1,0) have complex bilinear A·B=4, and the Sraw projected current row has factor two. The extra harmonic contribution is therefore 8 Γ_{03}/V after color sum. Equivalently for each commuting direction a, the projection C(a)=a∧ι_a/|a|² compresses to I/2 on either self-dual 3-plane, giving A C(a)B^T=2; trace of n⊥ colors is two and S factor two. Both derivations agree and require no isotropic average for this special pair. No complex conjugate is applied to B at insertion; its entries already define the opposite spin component.

Words (2),(3), blob 72170af7001bbbb355ebe1409d7f09eb4df5b1f1, gives literal centered ordered source contraction (D^-1−I)C^-1 and field-order minus. Together with Insertions this is Γ(p)=iγ·sin p C^-1/(ω+m) in native basis. The claimed Γ03(−e4)=−V^-1 Σ_AP sin²p4/(ω+m)<0 follows from the actual γ entries and AP sign-flip symmetry; other corner denominators positive. This matches the #949 raw source setup. Hence leading K_* =W0,N+8Γ03/V exact.

## 2. Independent derivation of matched outer errors

Use physical period-adjusted logarithms b_μ=h_μ/N_μ, so the exact quartic constant-commutator action P4(b) is O(4)×SO(3) invariant even for rectangular periods. The coordinate transformation is fixed diagonal and its determinant is a constant in the central prefactor. Choose the actual inner cutoff as a Frobenius ball |b|≤R β^-1/4, **not** a maximum-vector cube in unadjusted h. This is necessary for the tensor simplification of the inner core. In the outer estimate choose maximal b_i=r n and write b_j=r τ_j n+v_j. The sector conditions imply |τ_j|≤1, |v_j|≤r. Put δ=β^-1/2/r², v_j=r δ w_j, z−z_*(b)=β^-1/2 y. Then Jacobian for this measure is β^{-p} dr/r times bounded angle Jacobian, with p=(9V−3)/2; z Gaussian contributes β^{−(9V−9)/2} and transverse powers β^-3. The exact K–S integrand includes the native β/4 factor.

At nearby commuting c=r(1,τ)n, S_*(c)=0, dS_*(c)=0. By global S_*≤C|b|⁴ and smoothness, derivatives of order ≤4 satisfy the corresponding O(|b|^{4-j}) Taylor bounds. Hence

 S_*(c+v)=½ v^T B(c) v+O(r |v|³+|v|⁴),
 c r² I≤B(c)≤C r² I on the six selected transverse coordinates.

After multiplying by β the error is O(δ |w|³+δ²|w|⁴). The exact and quadratic reduced exponents both bound c|w|² from below by the exact valley comparison and the Hessian bounds. The z quadratic exponent expands about z_*(b), then freeze the positive definite z Hessian at c. Its error is O(δ r|w||y|²+β^-1/2|y|³), bounded by Cδ polynomial for r in a fixed small central chart. Exact z remainder uniformly ≥c|y|². Therefore |e^-A−e^-B|≤|A−B|(e^-A+e^-B) gives integrated error O(δ) with fixed polynomial insertions, not an uncontrolled exponent perturbation.

For the curvature itself, F_*(c)=0, d_v F_*(c)=O(r). Expand √β F_*(c+v)=r^-1 d_vF_*(c)w+O(δ |w|²). The z shift yields √β F=the preceding term +d_zF(c,z_*(c))y+O(δ polynomial). Clover transports and smooth normalizer/centered spin pair have differences O(|v|+β^-1/2|y|) when frozen at c. On the central compact chart no code divides by a vanishing Pf; normalized inverses are smooth there, or one can use the same polynomial source minor throughout. The product of two scaled curvature letters therefore has controlled O(δ) Gaussian integral error. This proves the desired outer estimate for the *subtracted* numerator as well as denominator, uniformly in maximal angular variables.

The max-sector domain has slight deformations in scaled w: the allowed condition is τ_j²+δ²|w_j|²≤1. For fixed w the removed strips in τ have measure ≤C δ² |w|²; Gaussian tails give the same integrated O(δ²), independent of r. For the matching ball the actual cutoff condition is

 r sqrt(1+Σ τ_j²+δ² Σ|w_j|²)≥Rβ^-1/4.

The flat c cutoff is the same without the δ² term. Near its boundary r~Rβ^-1/4 times a factor bounded away from zero and infinity, δ=O(R^-2). For each fixed τ,w the log-radius mismatch is bounded by C R^-4|w|² on bounded w; the Gaussian tail controls large w. One can bound directly using min(C R^-4|w|², C log(1+|w|)) after solving the threshold, or split |w|≤cR and the complementary exponentially decaying tail. This boundary error is O(R^-4) after dr/r. Thus the maximum-sector proof genuinely matches the Frobenius inner cutoff instead of using an incompatible angular domain. Local smooth cutoff boundaries at fixed small r are harmless by the same estimates.

Finally ∫_{r≥cRβ^-1/4} δ dr/r≤C R^-2. The regular Gaussian term on the outer region is exactly the Morse-Bott density with cutoff on c; this follows by the explicit coordinate Jacobian and combined v,z Hessian in the normal directions (z_*(b) re-centering is triangular). Its K_MB response differs from K_* by O(r) uniformly near any center: shifted gauge soft-projector compression A C(a)B=2, all other gauge Fourier modes uniformly gapped at each fixed N, AP fermion invertible near center, clover and source rows analytic. The soft projector at a≠0 has derivative estimate uniform in angle since |a| bounded below on each max chart; alternatively use the same explicit reduced Hessian. Thus the density dr/r times difference is integrable. Removing the flat cutoff has error O(Rβ^-1/4) at fixed R. Away from centers fixed compact regular patches have normal Hessian uniformly invertible, and source polynomial bounded including zeros, so standard dominated convergence applies. This establishes outer limit I_N with error ≤C_N R^-2, not merely its order of magnitude.

## 3. Inner/core and exact coefficient audit

At fixed R rescale b=β^-1/4 k in the Frobenius ball and z−z_*=β^-1/2 y. Uniform dominated convergence on bounded k and Gaussian y gives quartic P4(k) from the constant commutator (proved independently in my earlier note), independent centered normal Gaussian and soft curvature C2(k). The h-dependent smooth weights tend the central constants. The normal K–S contribution tends W0,N, cancelling that part of K_* Z. For the remaining soft insertion integrate over the **period-adjusted Frobenius ball**. Rotational invariance of P4 and Lebesgue measure under O4×SO3 makes its curvature covariance scalar on the 18-dimensional harmonic 2-form/color space; its trace is ||C2||²=2P4 in the normalization F_T/g. Since the 3 color sum, A·B=4 and raw S factor2 give multiplication 24/18, the weighted soft scalar is (8/(3V)) P4 Γ03. Subtracting 8Γ03/V leaves (8Γ03/(3V))(P4−3), exactly the factor claimed. This argument does not require rotational invariance of the full finite lattice; it is only the invariant leading quartic model in b variables, valid after their constant Jacobian is included.

Homogeneity in 12 dimensions gives exact

 ∫_{|k|≤R}(P4−3)e^-P4 dk = −(R/4)∫_{|k|=R} e^-P4 dΣ.

The zero set on S¹¹ is the compact rank-one unit matrix locus (S³×S²)/simultaneous sign, codimension six. Its normal Hessian is positive everywhere by the same commutator derivative image; compactness gives uniform lower bound. Ordinary angular Morse-Bott Laplace at scale R⁴ gives ∫_{S¹¹}e^-R⁴P4(ω)dΩ ∼ c_* R^-12 with c_*>0. Thus the surface integral times R tends c_*. The log coefficient of the central quartic partition is c_*/4 (radial ∫_{1}^{β^1/4 ε} dr/r), not c_* itself. Multiply the same central normal Gaussian/Haar/Pf prefactors and sum center charts to obtain exactly −(8Γ03/(3V)) L_N for the subtracted core limit, where L_N=lim β^p Z/logβ.

Take β→∞ at fixed R, then R→∞ using outer O(R^-2), inner boundary limit. Therefore the original claimed coefficient is rigorous:

 E(Kraw Sraw)=K_*+[I_N/L_N−8Γ03/(3V)]/logβ+o(1/logβ),
 I_N=∫_{regular flats}(K_MB−K_*) dμ_MB.

The core contribution is nonzero for the time-neighbor test Γ03<0; its sign is positive in the displayed correction. A nonzero total coefficient still needs a bound/evaluation of I_N, and no sign was established from these deductions alone.

## 4. Regular fermion zero sets and exact algebraic sign-reduction

Regular commuting angles θ_μ for fundamental H_μ=e^{iσ·n θ_μ} have charged adjoint momentum shifts ±2θ_μ/N_μ, neutral ordinary momenta. The free overlap kernel zero requires all sin p=0 and mass parameter W=−1+Σ(1−cos p)<0, hence p=0. Neutral AP excludes this. For a charged sector AP shifts can simultaneously cancel only if every 2θ_μ equals π mod 2π, i.e. θ_μ=π/2 mod π all four axes. These are regular tuples with noncentral holonomy (adjoin the common orbit). At them the massless Pf may vanish, so use the polynomial two-slot weight rather than D^-1; gauge Hessian remains regular. The complete relative numerator K_MB dμ_MB is continuous through such sets because the fixed finite Gaussian curvature response is smooth (the charged gauge momenta cannot be zero there) and the fermion coefficient is a bounded polynomial Pf minor. Near the enhanced centers the fermion is uniformly invertible at each fixed N.

A concrete exact reduction of I_N is available for sign certification. In full link coordinates at a regular flat configuration, gauge orbit dimension 3V−1 and four Cartan holonomy variables give the flat manifold. The normal Hessian is the transverse Wilson curl quadratic. For each nonzero real covariant momentum eigenmode of d_0^*d_0 with λ=4Σ sin²(q_μ/2), the gauge orbit metric Jacobian contributes λ^{1/2}, while the three transverse directions' Gaussian determinant contributes λ^{-3/2}; net λ^-1. The orbit is SU2^V/U1 with stabilizer the fixed-volume Cartan group, so its coordinate volume prefactor independent of θ once this differential metric factor is included. The four constant neutral holonomy coordinate metric entries are V/N_μ², independent of θ. Thus after integrating the common orbit and discrete Weyl, the regular MB density, up to a fixed positive factor, is

 dν(θ)=Pf(CD_θ) [∏_{k periodic} λ(k+2θ/N)^−2] d⁴θ.

Here neutral momentum determinants excluding zero, collar value W(I), global Haar normalization and normal Gaussian factors are all constant; the two charged sectors have equal product by k→−k and are counted as two real color sets. This derivation can equally be made in enlarged full gauge variables because exact tree gauge is Haar measure preserving and its action quotient retains the changing orbit Jacobian; it does not divide by stabilizer in the enhanced chart. At regular flats the stabilizer dimension is constant. The ratio to L_N removes the overall constant.

The charged massless Pf factor is, up to neutral positive constant,

 ∏_{p AP} [(1+W(p+2θ/N)/R(p+2θ/N))/2]^2,

because the two charged sectors have equal determinants and the positive Pf square root gives the determinant of one charged spin-color block. Its zeros above are handled by the polynomial insertion. Thus the regular weighted integral is a four-dimensional signed algebraic trigonometric integral over the compact angle torus/Weyl. Its free curvature and spin factors come from finite explicit shifted momentum sums, with no interacting integration. For example in the f± plane basis the clover same-helicity contraction at a momentum q has real coefficient

 [(c_1²+c_2²)(s_3²+s_4²)+(c_3²+c_4²)(s_1²+s_2²)]/[4Σ_i sin²(q_i/2)],

where c_i=cos(q_i/2), s_i=sin q_i; this follows by evaluating the squared contraction of the clover-weighted bivector with q_i^lat=2 sin(q_i/2). At q=0 its directional limit is 2, exactly the soft term. Multiply its Fourier phase and the opposite charged spin propagator phase with the actual field-order color contraction. Both factors can be kept in exact algebraic form. Their position-space Fourier sums need not preserve modewise positivity; further Γ and phases in the unreflected K–S test are not a positive measure. Consequently Pf positivity and local Gaussian positivity alone do not imply a sign for I_N, or guarantee a nonzero total (the positive core can be cancelled).

This is an exact target for a future *certified* finite quadrature (e.g. rational parameter t=tan θ/2, algebraic roots for the finite momentum phases, analytic near-center subtraction and interval bounds on remaining compact cells). The nonintegrable bare density near each center should never be integrated by itself: subtract K_* first as above, and bound the residual dr coefficient using finite derivative estimates. I did not obtain an exact sign certificate for the full integral even for the smallest allowed even-volume shapes; no rounded numerical value is offered as proof. The matched coefficient formula is complete, while its actual sign/nonzero value remains a different problem. All results are at fixed finite N, with no uniform β~log N or physical Ward normalization transfer.
