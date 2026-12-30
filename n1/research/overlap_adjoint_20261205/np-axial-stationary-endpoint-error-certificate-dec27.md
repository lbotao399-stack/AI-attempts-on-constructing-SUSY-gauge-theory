# Quantitative stationary ideal axial endpoint criterion, exact primitive cancellation, and bounds

Research-only. No score edits, native physical NLO, numerical stationary sign or beyond-all-orders claim. Companion np-axial-W4-admitted-stationary-source-limit-dec27.md proves stationary regularity under original ideal hypotheses; np-axial-W2-wave-fitted-stationary-generator-dec27.md and np-axial-weak-Z4-stationary-contraction-dec27.md give signed local Pole criterion. This note makes the stationary value computable with explicit a posteriori error budget, and identifies a genuine obstacle to an unjustified large-L continuum approximation.

## 1. Exact primitive relation between direct source defect P3 and complete Pole

For any fixed nonzero internal momentum p, let R,Z be soft unmarked and marked-difference raw centered residues and H_p occupied reference. The forward full graph C=Q_pP_-R P_+H'_0 and its occupied denominator B=H_pP_-R P_+H'_0 satisfy B=−M_+ C with M_+=(P_++X_p)P_+, because M_+ annihilates the fixed lower chirality, while M_+ acts as identity on H_p. Similarly B_Z=−M_+N_Z at both forward and flat marked responses. Let Z0=N_Z0(p) be the leading flat native−phase graph, and N_Zf,N_Zb the projected raw marked first derivatives. Then complete mixed graph source
 ΔC_f=N_Zf+Z0 M_+ C_f,
 ΔC_b=N_Zb+C_b M_+ Z0.
For the plus-bra internal derivative M_+'=(1−M_+)Z0 M_+, direct algebra gives
 C_b M_+ΔC_f+ΔC_b M_+C_f+C_b M_+' C_f
 = C_b M_+N_Zf+N_Zb M_+ C_f+C_b M_+Z0 M_+ C_f,
since C_b Z0=0 (C_b's input is occupied and Z0 output complementary). This equals the **negative** of the graph-normalization portion of the direct second-order source mark M2=N_Z2−N_Zb B−C_b B_Z+C_b B_Z0 B. Both expressions use identical signed color contraction and gauge covariance. Thus primitive local p_a correction equals
 −h1−m_total_tree_Z+n_raw_double,
where m_total_tree_Z is direct normalized graph P3 of total tree native−phase difference, n_raw_double the direct raw N_Z2 term, and h1 the phase W4+fitted W2 unit read. For a pure map difference with no raw double pole on cover, this is exactly −h1−m_map. The harmonic finite-grid exception must be treated separately (previous map/source proof). This identity is compatible with full Pole zero for map and unit phase: normalization by direct P3 is what introduces the minus sign. It does not equate actual short/masked placement or accumulated physical source factors.

## 2. Exact stationary input, computable cumulative alias tails
Pinned November blob693327be pp51–57 (8.2),(8.5),(8.9),(8.10),(8.12) gives cumulative diagonal gauge covariance on real punctured torus, from bare initial aliases plus independent block noise ages; H(0)=I and uniform ellipticity supply K=d†Hd. Fixed L,J≥6,κ>0 are parameters (November §7.1 explicitly 'Fix β>0 and block-noise constant κ>0'; Stationary §1 says sufficiently large power of three L and same fixed J). This is a family of prescribed ideal constructions, not one numerical L=3 choice. Do not quote a universal numerical coefficient without specifying a concrete admitted scheme/parameters.

For p∈[-π,π]^4 and centered r, u=p+2πr. Cumulative width M=L^h. One-coordinate box bound |B_M(u/M)|≤1 for r=0 and ≤min(1,(2|r|−1)^−1) for r≠0, by real sine denominator. Same upper bound for limiting sinc(u/2). Thus
 S_J = 3+1/(2J−1)
 bounds the full one-dimensional sum of squared J-box weights: r=0,±1 cost≤3 and monotone integral bounds remaining 2Σ_{r≥2}(2r−1)^−2J≤1/(2J−1). Four-coordinate sum≤S_J^4. Normalized gauge line factor length M contributes |f1,l|≤M |b_M|^J, overall covariance factor M^-4, so the propagated independent noise age h has norm≤κ^-1 M^-2 S_J^4. Exact positive noise tail after H:
 η_noise(H)=κ^-1 S_J^4 L^-2H/(1−L^-2).
This is in diagonal G before transverse projection; no exchange of coupling/volume limits.

Separate the principal bare pole as donor (8.10); for nonprincipal limiting alias r≠0, |u|≥π and line/M ≤1, so outside max-coordinate |r_i|≤R (R≥1), union bound and integral give
 η_gauge_alias(R)≤8 S_J^3 π^-2 ∫_R^∞ (2x−1)^−2J dx.
This bounds regular real-p momentum covariance tail, exact finite sine formula has analogous numerical factor by (8.6). Differentiating boxes on a smaller strip pays fixed extra polynomial powers; use the same tail bound with those powers retained. Principal pole regularization via (8.10)–(8.13) avoids differentiating an apparent complex singularity. On the real torus K from G is the transverse precision (effective inverse on quotient). Its stationary value can be computed with noise and alias truncation errors and two-sided eigenvalue bounds; propagate errors by inverse resolvent identity on a common positive gap after pole removal.

Free stationary centered spin
 K_*(p)=Σ_{r∈Z^4} w(u)^2 k(u),    k(u)=−2iγ·u/|u|²,    w(u)=∏sinc(u_i/2)^4
and exact flat native−phase difference Z0_K=Σ∂_μ(w²) k(u) Γ. Nonprincipal spin alias tail≤16 S_4³ π^-1 ∫_R^∞(2x−1)^−8 dx (factor2 from k norm), differentiated analogously. Principal term explicit. Band projection via ratio (5) and local spectral derivatives analytic through zero. Z0 raw bounded and projected graph O(ρ²) since both external factors vanish once. These are explicit controllable alias tails independent of the bare width.

## 3. Fixed stationary residue iteration with a posteriori certificate
Let ρ(p)=|e^{ip}−1|, D_*=P_-+ΓP_*, A_*(p)_l stationary normalized gauge mean column in any real root-equivalent representative (use actual tree for differentiability). Smooth weight w_l=w_L(ell), M_l coordinate-order path moment at incoming zero, ell=(p+2πl)/L, R0=−2iγ_e. Define U(p)=D_*(p)R^{stat}(p), Z(p)=D_*(p)R_Z^{stat}(p), with common U(0) fixed by native free Ward and Z(0)=0. Previous notes proved exact soft graph formula and native−phase source recurrence. On punctured domain the stationary affine maps are
 F_U[U](p)=D_*(p)L^-2 Σ_l [w_l D_*^-1(ell) U(ell)+M_l R0] A_*(p)_l,
 F_Z[Z,U](p)=D_*(p)L^-3 Σ_l [w_l D_*^-1(ell) Z(ell)+(w'_l D_*^-1(ell)U(ell)+M'_l R0)Γ] A_*(p)_l.
w′,M′ differentiate only the incoming spin momentum at fixed gauge mode; source a scales 1/L. These formulas are for regularized actual ideal source, not arbitrary alternate quotient differentiated at zero. Combined root gauge Ward and actual tree analytic kernels ensure correct common values and continuation.

On same-value differences use ||δU||_ρ=sup_{p≠0}||δU(p)||/ρ(p). The homogeneous factor is
 t_U = sup_p L^-2 Σ_l |w_l| ||D_*(p)D_*^-1(ell)|| ||A_*(p)_l|| ρ(ell)/ρ(p),
and t_Z=t_U/L. Previous proof showed t_U≤C/L with constants from actual donor spectral bounds, root-corrected A0 and spin norms; if necessary include this additional finite contraction requirement in admitted L choice. For a *concrete* numerical certificate one may interval-enclose this finite symbol supremum, including analytic zero limit 1/L, rather than evaluate giant unspecified C. Cross forcing norm s_ZU is same expression with L^-3 |w'_l|. Let approximations tilde U,tilde Z have exact common values and residuals against **fixed stationary** maps r_U=||tilde U−F_U tilde U||_ρ, r_Z=||tilde Z−F_Z[tilde Z,tilde U]||_ρ. If gauge/free coefficient tails not exact, include their certified map errors in r. Then rigorous a posteriori errors
 ε_U≤r_U/(1−t_U),    ε_Z≤(r_Z+s_ZU ε_U)/(1−t_Z).
It is false to bound stationary residual by difference of two finite-generation outputs with different K,D,A. This test compares to fixed stationary operators only. Once approximations to stationary pole-free symbols are available, residuals can be enclosed on finite real momentum cells plus analytic derivative bound near p=0 (same Ward value removes division by ρ). Gauge representative used for bounded norm need not individually be C¹; use actual rooted analytic combined rows for residual regularity.

Primitive raw graph residues propagate these errors explicitly without pole blowup:
 ||δR_l||≤C_D L^-2 |w_l| ε_U,
 ||δR_Z,l||≤C_D L^-3(|w_l| ε_Z+|w'_l| ε_U).
Indeed ||D^-1(ell)|| ρ(ell)≤C_D by Bands. Form C and ΔC through exact projected residue and flat Z0 graph normalization; matrix norm telescoping handles Z0 approximation too. This is a concrete stationary source fixed-point solver/certificate for C1 and Z1,4, not only existence proof. No actual numerical residual certificate yet executed for admitted L.

## 4. Finite-age recursion and tail error for local p_a
Full primitive W4=½E(C)^2, Z4=E(C)E(ΔC), and stationary local endpoint formula from weak-Z4 note:
 p_a=−J(W2*)−R4(W4*) + P_bra(Z4*) + P_bra,conn(W4*,Z0*).
At q_f→0 J=0. These are fixed linear contractions of actual occupied projectors and source shapes, not native masked P3. For each inherited primitive graph C′=E_p† C E_h. Differentiate marked native source and add unit phase derivative, using fine a=a_out/L. Because E_p† kills occupied and E_h lies occupied, the derivative on C combines exactly to E_p† ΔC E_h/L. Thus
 ΔC′=L^-1 E_p† ΔC E_h + R_p C E_h+E_p† C R_h,
 R_p=Q_c(∂_{q_c}E_p†+L^-1∂_a E_p†)Q_f,
 R_h=P_f(∂_{q_c}E_h+L^-1∂_a E_h)P_c.
Both input/output gauge momentum kept fixed under simultaneous external spin gradient. ∂_a ends use actual leading flat native tree source (explicit stationary alias derivative); all derivatives are of the same rectangular compression on the analytic projector, not arbitrary unprojected inverse. This formula follows from chain rule under fixed output reference. Finite age thus needs only stationary primitive soft U,Z plus explicit free end derivative rows; no other unknown hard-momentum stationary source Hessian in this local endpoint. The primitive soft Z includes actual native source derivative, not phase-only guessed.

Let a_h=||W4 age h||_c, z_h=||Z4 age h||_c in the original weighted rooted four-slot norms. Four-open transfer from Loop(4) gives a_{h+1}≤ρ4 a_h, z_{h+1}≤ρ_z z_h+b_A a_h, with ρ4≤CL^-2<1, ρ_z≤CL^-3<1 and b_A finite end-derivative/source response coefficient in same fixed working rates. b_A can be bounded by products of open-end absolute sums and one differentiated end, including the actual L^-1 mark factor (fixed finite number of terms); source A norms explicitly computable from flat source/analytic compression. This avoids claiming derivative-age factor independent of L. Set ρ=max(ρ4,ρ_z). Then
 a_h≤a0 ρ^h,
 z_h≤z0 ρ^h+b_A a0 h ρ^{h−1}.
Age cutoff H has exact upper tails
 E_W(H)=a0 ρ^H/(1−ρ),
 E_Z(H)=z0 ρ^H/(1−ρ)+b_A a0[H ρ^{H−1}/(1−ρ)+ρ^H/(1−ρ)^2].
Use original actual admitted contraction constants or safely 1/2 only when its strict choice applies; no extrapolation from small L numerics.

Pole reader norm: for each four-slot coefficient, ≤6 internal pair choices, all external matrix factors after soft amputation normalized by Fa, bounded finite spin/color constant c_ℓ (for individual unweighted slot coordinates one may take generous c_ℓ=2 after grouping the explicit normalized trace, then account any orientation basis multiplicity). Unit phase contraction B--=−iP∂P Q has bounded op norm. Plus-bra Mplus=(P_++X)P_+ has ≤1+C/ρ. Its source derivative Mplus'=(I−Mplus)Z0 Mplus has ≤C_Z(ρ+C+1)^2 since Z0=O(ρ²). Therefore age-reader constants can be taken
 B_W=6 c_ℓ( ||B--||∞ + ∫||Mplus'|| dp/(2π)^4 ),
 B_Z=6 c_ℓ∫||Mplus|| dp/(2π)^4,
with any explicit additional finite orientation/color count required by the chosen raw norm (using full 12-slot matrices and absolute row norm already includes them). These are finite explicit integrals of known free stationary projector and flat Z0. Total age error ≤B_W E_W(H)+B_Z E_Z(H). For Mplus singular integral, on Euclidean |p|<ε, ρ≥2|p|/π and ∫ρ^-1 dp/(2π)^4≤ε³/(48π). For cutoff on ρ instead enlarge ball by π/2. On complement ρ^-1≤π/(2ε). Thus no hidden infinite constant or need to bound a periodic singular p=0 plus bra value.

## 5. Practical interval / quadrature error and sign criterion
For primitive or finite-age block define arrays of spin graphs C_a, ΔC_a (gauge alias plus direction) and covariance G. Frobenius block contraction bound
 |proj_Fa Σ_{a,b}G_{ab} C_a B D_b| ≤ ||Fa||_F^-1 ||G||_op ||B||_op (Σ||C_a||_F²)^1/2 (Σ||D_b||_F²)^1/2.
This follows by Hilbert-Schmidt Cauchy and viewing G⊗B as a block operator; include known color factor. Difference of two evaluations bounded by telescoping the four factors, using residual source errors §3 and certified free/gauge coefficient tails. Use it for B--, Mplus and Mplus', latter two with their explicit soft bound. Finite-age propagation of error uses the exact linear end recursion §4 and derivative norm products, so its constants depend on chosen finite H only.

For quadrature, integrate each age on final output p plus finite internal alias sums, not a raw mesh with untracked singular aliases. On |p|<ε bound by C0 ε⁴+C1 ε³/(48π) (using normalized volume and explicit Mplus bound; adjust volume constant). On complement enclose derivative of full block integrand L_F(ε) by product rule/analytic smaller strip, e.g. interval cell bounds on known free symbols. Ordinary N^4 mesh cells have max displacement2π/N, so error outside boundary cells ≤2π L_F(ε)/N. Boundary/inside cells bounded by analogous enlarged radius ε+2π/N using integrable shell estimate; no p=0 sampling of singular plus-bra contraction. Regular tree W4 part analytic and can use Fourier exponential error from previous note. This supplies a fully explicit a posteriori sign criterion for any fixed admitted L,J,κ:
 |p_a−p_hat| ≤ E_alias+E_noise+E_fixedpoint+E_age+E_mesh.
Each term above has finite explicit formula in terms of calculable symbol norms/residuals. If p_hat exceeds total error in absolute value, sign certified. No numerical certificate yet run at an admitted L; observed first-gen p_a≈.0165 in small L3 quadrature and varying finite α are not errors/residuals for this stationary problem. The fixed-point maps for actual stationary kernels must be evaluated first.

## 6. Why not a naive L→∞ sign extrapolation
For any finite centered alias r, ell=(p+2πr)/L=u/L, incoming stationary minimal gauge vertex at soft momentum yields raw primitive residue R_pre≈L^-1 r(u) with
 r_ν(u)=2 w(u) γ·u γ_ν γ_e/|u|²−2i m_ν(u) γ_e,
 w(u)=∏sinc(u_i/2)^4,
 m_ν(u)=[s_ν(u)−1]/(iu_ν) Σ_{A⊂other axes} |A|!(3−|A|)!/24 ∏_{j∈A}s_j(u),
 s_j=sinc(u_j/2)^4.
The map derivative is similar with ∂w and incoming derivative of coordinate path m(v,u). Stationary incoming Z_R is plausibly suppressed by extra L^-1 and common zero, but one must control uniform source slopes as L varies. More importantly this continuum alias approximation is **not uniformly dominated by spin filter weights**: the empty before-subset in m_ν has no suppression in the other three coordinates. At fixed u_ν and large transverse aliases, this path piece is O(1); covariance behaves |u|^-2, and such three-dimensional alias sums can grow with L. Its soft graph is pure root-gauge rotation (C_f=m Q_p PM), and alternate root-phase correction may remove some of it; however exact cancellation between spin smoothing power4 and rooted gauge smoothing/patch cannot be assumed. The original Curved primitive derivative estimates permit L-dependent constants. Thus large-L continuum universal finite integral or uniform sign from first-generation data would be unjustified. Use the fixed admitted L a posteriori criterion above, or prove additional exact cancellation before invoking uniform large-L limits. This is not a proof of divergence of the actual endpoint, only a precise missing dominated-bound supplier.

Conclusion: the signed actual **ideal stationary** endpoint is a parameterized computable number, with exact residue equations, finite-age recursion and certified error prescription. No evaluated rigorous sign for admitted large L. Even a sign there would not determine physical NLO without actual masked/source placement and accumulated axial running (which can change normalization). Keep unmasked ideal result separate from native source-tag audit.
