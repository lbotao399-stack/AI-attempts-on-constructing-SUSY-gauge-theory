# Quantitative overlap sampling, exact minimal kernel, and size of an admissible smooth pilot

27 December 2026 UTC. Signed 947_breaking_scope. Research only, no repository/grade writes, no numerical claim. Inputs: fixed smooth irreducible c2=±1 connection with local cubic/B wedge constructed in np-minimal-index-explicit-pilot-and-B-row-audit-dec27.md, uniform fixed-smooth discrete H^m proof in np-raw-FD-zero-mode-cutoff-bound-dec27.md, weak row first-difference identity in np-raw-FD-weak-row-local-kernel-mobility-dec27.md. Here the connection including both perturbations is fixed before cutoff. Constants may depend on that connection, physical box, and chosen profiles. This supplies a convergence rate and eventual exact minimal overlap kernel independent of a separate qualitative index theorem, but does not numerically calibrate the constants.

## 1. Gauge-covariant weak consistency on arbitrary fine lattice vectors

Use literal half-overlap D=(1+Γ signH)/2, H=Γ(W−1), W=B+K with B=½Σ(T_μ−I)(T_μ^-1−I) and K=aγ·∇_c. H²−1=W*W−2B. The Safe gap gives uniform bound on f_*(H²), f_*(t)=(t^-1/2−1)/(t−1). Exact operator identity
 2D−K=B+(W−1) f_*(H²)(W*W−2B).
This holds for every lattice vector, not only a zero mode. For a fixed smooth exact-edge gauge refinement, plaquette defects O(a²). Commutator [T_μ,H] and [T_μ,W*] have operator norm O(a²), so [∇_μ,f_*(H²)] has norm O(a) by gap analytic functional calculus. Pair against any lattice Y and move (W−1)f_* to it; B and W*W integrated by parts exactly as previous weak row proof gives
 ** |〈Y,(2D−K)v/a〉_{2,a}| ≤ C a (A₁(Y)+a||Y||₂) A₁(v). **
The constant uses fixed smooth curvature sup, no v regularity beyond discrete first differences. This is a discrete H¹→H^-1 consistency estimate, not a false operator norm O(a²) on arbitrary finest modes.

Define covariant piecewise constant interpolation P_a v on each physical cube c_o by parallel transport of v(o) along straight segment o→x. The connection acts on the adjoint spin-color bundle; AP spin line is carried along the same path. Every transport is unitary, so ||P_av||_{L²}=||v||_{2,a} exactly, Γ commutes with P_a. The adjoint sampling Q_a φ(o)=a^-4∫_{c_o} U(o,x)φ(x) dx obeys ||Q_aφ||₂≤||φ||₂ by Jensen. It also has A₁(Q_aφ)≤C||φ||_{H¹}: compare neighboring cell averages by translating x→x+aμ and covariantly integrating derivative of φ along the segment. The composed transport via two site bases differs from the direct path by a small triangle/quadrilateral holonomy O(a² sup F), uniformly by curvature variation of parallel transport. Jensen and summing the cells gives the stated bound (holonomy error divided by a costs O(a)||φ||₂). This proof is local in smooth frames and AP signs are compatible across cell boundaries.

Now compare the true covariant weak derivative of P_a v to interpolation of the centered finite covariant derivative. On cell interiors, ∇_μ U(x,o)=O(a supF) in a smooth frame (radial parallel transport identity, derivative inserts integral of curvature along segment); contributes O(a)||v||₂ to the weak derivative. Across face between c_o and c_{o+μ}, transported jump is U(x,o)[T_μv(o)−v(o)] + O(a² supF)|v(o+μ)|. The latter error paired with H¹ test φ is O(a)||v||₂||φ||H¹ by the standard scaled trace bound Σ_faces a∫face|φ|²≤C(||φ||²+a²||∇φ||²) on cubes; this bound follows by the one-dimensional fundamental theorem and Cauchy along the normal segment.

The principal face term is a³Σ_o〈d_o,F_o(φ)〉, d_o=T_μv(o)−v(o), F_o transported face average in the o frame. Pairing P_a∇_{c,μ}v against φ gives exactly a³Σ_o〈d_o,[Q_aφ(o)+T_μQ_aφ(o)]/2〉 by shifting the backward difference. The difference of these test averages has bound
 Σ_o a⁴|F_o−(Q_aφ(o)+T_μQ_aφ(o))/2|² ≤ C a²||φ||H¹².
Indeed compare face to each adjacent cell average by the normal fundamental theorem in the common radial frame at o, using ∇φ plus O(a)φ from frame derivative. Face/volume transport mismatch for second cell O(a²)φ as above. Explicitly each average difference from the derivative piece is at most C a^-1 ||∇φ||_{L²(two cells)}, giving a² times the sum after weighting a⁴; bounded overlap of neighboring cells. Cauchy with d_o=a∇^+v then yields for each µ the H^-1 error O(a)(||v||₂+A₁(v)). Distributional formula includes all face jumps and has no hidden global seam term because actual bundle transports/AP spin tested covariantly. Thus
 ||D_cont P_av−P_a γ·∇_c v||H^-1 ≤ C a (||v||₂+A₁(v)).
Here D_cont denotes full massless covariant continuum Dirac on fixed smooth bundle. Using the previous exact overlap weak estimate with Y=Q_aφ gives the decisive bound
 ** ||D_cont P_av||H^-1 ≤ C[||2D_a v/a||₂+a(||v||₂+A₁(v))]. **

The discrete elliptic estimate from fixed smooth chart proof applies to arbitrary vectors at order m=0:
 A₁(v)≤C(||D_av/a||₂+||v||₂).
Its proof uses flat overlap symbol |D0(p)|≥c|hat p|, uniform O(a) norm difference in extended smooth-link chart, and bounded cutoff commutator [χ,D]/a with exponentially small chart leakage; not an assertion on rough fields. Thus
 ||D_cont P_av||H^-1≤C(||D_av/a||₂+a||v||₂), for sufficiently fine a (absorb a||D_av/a||₂ in C).

## 2. Quantitative exact minimal lattice kernel from GW pairing

Let K=ker D_cont of complex dimension4 all in favorable chirality (prior localized smooth connection proof; unwanted chirality none). On L² orthogonal complement continuum elliptic Fredholm coercivity gives
 ||(1−P_K)w||₂≤C||D_cont w||H^-1.
One proof: elliptic estimate ||w||₂≤C(||D_cont w||H^-1+||w||H^-1); if coercivity failed on complement, normalized sequence with derivative→0 has strong subsequential H^-1 by compact embedding, then strong L² by elliptic estimate, limit nonzero kernel orthogonal to K contradiction. This holds for distributions w∈L², including P_av (not necessarily H¹ across cells). Combining §1 gives
 ** ||(1−P_K)P_av||₂ ≤ C(||D_a v/a||₂+a||v||₂). **    (1)
The interpolation isometry is crucial.

Choose fixed η>0 with Cη≤1/4, and a small enough C a≤1/4. Let E_low be spectral subspace of D_a†D_a with singular values≤η a, also choose η a<1. Every v∈E_low satisfies distance in (1)≤½||v||₂, so P_K P_a injective E_low→K, dim≤4. Chirality commutes with D†D by overlap GW, and P_a preserves chirality, so E_low contains **no** unwanted-chirality vector: its continuum K projection would vanish contrary to (1).

For lower count, sample four smooth orthonormal continuum zero modes at lattice sites in the fixed bundle frames. Their lattice Gram=I+O(a) by cell quadrature and uniform smoothness. Exact-edge Taylor on smooth sampled φ gives W S_aφ=a S_a D_contφ+O(a²) and W*W S_aφ=O(a²), B=O(a²), hence (H²−1)S_aφ=O(a²). Bounded f_*(H²) shows
 2D_a S_aφ = a S_a D_contφ+O(a²)
in weighted L². For kernel basis residual O(a²) uniformly on its finite span. Minmax for D†D gives at least four singular values≤C_sample a²; for a≤η/C_sample, E_low dim≥4. Therefore exactly four and wholly favorable chirality.

Now exploit exact GW pairing, avoiding reliance on a qualitative smooth index theorem for this count. Put P=D†D=(D+D†)/2 and L=(D−D†)/2. Overlap normality implies P and L commute; Γ-hermiticity ⇒ P commutes Γ, L anticommutes Γ, and L²=P²−P. If P eigenvalue λ satisfies 0<λ<1, L restricted to eigen-subspace is invertible and exchanges chiralities. If such λ were in E_low, an unwanted-chirality vector would exist. Hence all four E_low eigenvalues are exactly λ=0 (λ=1 excluded by threshold), and all other singular values exceed η a. This is a genuine exact **minimal kernel theorem with gap of order a**, for all a below thresholds given by fixed-connection constants. In particular it derives lattice index sign/multiplicity from smooth sampling and GW, consistent with pinned smooth index transfer. It is not a numeric threshold because constants in smooth chart/continuum elliptic estimates not computed. No latent additional lattice zero modes can occur for smaller a.

For exact lattice kernel v, (1) gives distance of P_av from continuum K ≤Ca||v||₂. Conversely sampled smooth zero modes have distance to lattice kernel ≤C a by their D residual O(a²) and nonzero gap ηa. Choosing aligned orthonormal bases by polar decomposition of their almost-isometric projections gives pairwise lattice L² differences O(a) from sampled continuum basis. This is stronger than qualitative subsequence convergence.

## 3. Pointwise/source determinant convergence rate on fixed smooth geometry

Uniform discrete H^m estimates from prior fixed-smooth proof hold for every normalized lattice zero mode and for each sampled smooth continuum mode, with constants depending on m and fixed connection. Their aligned difference has L²=O(a), H^m=O(1). In chart cutoffs use Fourier split at physical momentum R: low part point norm≤C R²||f||₂, high part ≤C R^{2−m}||f||H^m for m>2, because discrete Fourier density is bounded by 4D shell count up to Brillouin zone and |hat p|/a comparable physical p there. Optimize R∼a^-1/m, below lattice Nyquist, giving
 ||v_a−S_a v_cont||_∞ ≤ C_m a^{1−2/m}.
For ordered first k discrete derivatives, same Fourier argument gives error O(a^{1−(k+2)/m}) for m>k+2, and exact-edge consistency of sampled smooth derivative gives additional O(a). Transition/frame cutoffs cost bounded product derivatives. Thus for any fixed θ<1, choose m large enough to obtain O(a^θ) local pointwise and for each required finite derivative. Smooth clover and centered derivatives converge O(a) (or better with symmetric definitions) after physical a powers; profile quadrature similarly. The highest-spin 3×3 cubic wedge and the smeared four-slot B×T† determinant therefore differ from their fixed continuum values in physical weighted kernel frame by O(a^θ) for each θ<1, including orientation-invariant absolute value. If limiting determinant magnitude d_*>0, any a with C_θ a^θ<d_*/2 certifies nonzero exact lattice wedge. Actual source normalizer scalars and complement Pfaffian orientation multiply it separately; no gauge-average sign inferred. The cutoff E_cut mismatch instead tends zero on this fixed smooth family (previous bound), consistent with continuum B=∂J.

## 4. Explicit sufficient collar scale and resource estimate

For a smooth unitary connection on an elementary square, exact nonabelian variation of holonomy across strips gives ||1−U_p||≤a² sup_square ||F_{μν}|| (fundamental op norm), because all transports are unitary and integrate curvature over area; can prove by ODE differentiating one side, no Abelian assumption. Thus strict positive-collar radius 1/960 from earlier normalization proof is ensured by
 N≥sqrt(960 M_F) on unit torus, M_F=max_{x,μ<ν}||F_{μν}(x)||.
This is a sufficient fine scale, not necessary; actual collar support may allow larger margins, and all actual plaquettes must still be checked.

For canonical BPST regular connection in t_a=−iσ_a/2 convention, individual fundamental curvature plane max is 2/ρ² (F^a components ±4ρ²η/(r²+ρ²)², generator norm½). Outer cutoff contributes C_R ρ²/R⁴ in fixed annulus. Cone bump of prior note with amplitude s/ρ and radius ε contributes at most C|s|/(ρ ε)+C|s|/ρ²+C s²/ρ²; second fixed-jet bump at y contributes a term controlled by its small amplitude and support, e.g. O(|s_2| ε_2) to curvature if quadratic amplitude and fixed second jet. For fixed small parameters these are finite. BPST part alone gives illustrative sufficient N≥sqrt(1920)/ρ, about 438 at ρ=0.1 and 2191 at ρ=0.02. Neither value chooses verified small ρ for the uniform opposite gap or rank perturbation; actual threshold can be much larger, particularly because local determinant margin and η depend on perturbations. The sufficient bound is not a lower bound on necessary N.

One full spin-color vector has 12 N⁴ complex numbers, double complex ~192 N⁴ bytes: at N=438 alone ≈7.1 TB per vector; N=2191 ≈4.4 PB. Even before eigenbasis workspace, this excludes routine single-machine literal uniform grid under the conservative sufficient scale. A smaller explicit admitted fine-grid example might exist with optimized geometry or collar margin, but cannot be inferred by lowering N below verified conditions. Continuum adaptive PDE or toy lattice can test rank geometry but is not literal overlap certification.

## 5. Matrix-free eventual solver outline and error criteria

Use exact smooth patch edge transport with frame transitions and verified actual plaquette norms; fundamental links stored/computed as quaternions, adjoint action sparse shift, AP spin seams explicit. Keep Wilson H sparse/matrix-free. Uniform Safe sign approximation
 S_m=(H/16) Σ_{n=0}^m c_n (1−H²/256)^n,
 c_n=binom(2n,n)/4^n, gives certified tail ≤(H_bound/16) r^{m+1}/(1−r) with r≤511/512. Chebyshev/rational acceleration possible but require certified uniform approximation on actual spectral interval; no unbounded-cost stochastic sign claim.

Instead of repeatedly forming D†D by two D applications, use exact P=D†D=(D+D†)/2. On chirality ε subspace, P_ε P P_ε=½[I_ε+ε P_ε signH P_ε], one sign application per Krylov operation. Need absolute uniform sign error τ≪η²a² (eigenvalue gap of P) for reliable residual projection. If an approximate kernel vector has P-approx residual δ, its distance to exact kernel bounded by (δ+τ/2)/(η² a²) once geometric threshold established. Can compute four orthogonal vectors using block sparse eigensolver, certify residuals and span singular margin; compare actual determinant lower bound with source-row operator norm times kernel errors. Matrix-free sign polynomial tail cost m≈log(a²(1−r))/log r for this threshold, many sparse stencils; scalable methods memory still dominated by multiple vectors. Exact operator sign spectral enclosure and kernel count proof above prevent mistaking small nonzero modes for exact zero. Numerical implementation at affordable smaller N would need independent actual collar+gap+rank certification, not merely tolerance. No pilot run reported.

Signed 947_breaking_scope. Research proof only. No physical cubic coefficient or gauge-integrated convergence claimed.
