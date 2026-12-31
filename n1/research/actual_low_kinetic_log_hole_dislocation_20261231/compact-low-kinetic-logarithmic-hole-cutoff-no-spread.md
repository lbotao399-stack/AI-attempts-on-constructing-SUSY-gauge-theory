# Actual compact low-kinetic packet sharp action threshold via logarithmic holes, no pointwise spread cap

New deterministic extension of accepted B7-U13-actual-compact-spread-low-packet-sharp-action-without-max-weak-cap-dec31.md. Removes the pointwise spread cap entirely for packets with genuine natural raw kinetic upper E=O(R^-2). No retune of original fixed admissibility cap or new physical model. Conditional actual occurrence; does not cover arbitrary high-kinetic localized packet.

## 1. Setup and logarithmic scalar cutoff of finite-energy strong faces

Use original admitted overlap D (uniform Wilson polar gap, actual exponential coordinate kernels, actual covariant shifts T_μ, AP seam lifted). Let normalized compact ψ supported on raw cube side O(R), R→∞, with
E = Σ_μ ||(1−T_μ)ψ||² ≤ C R^-2,   ||Dψ||=o(√E).
Actual Dirichlet scalar diamagnetic nonsharp lattice Sobolev gives ||ψ||4²≤C E and E≥c R^-2. On fixed comparable enlarged hull with buffer cR assume total actual original Wilson chord action E_W≤A0 fixed; otherwise desired action lower is automatic. No max plaquette cap beyond original fixed admission, no ||ψ||∞ bound.

Choose cap δ_R=(log R)^(-k), fixed 0<k<3/8. Strong physical faces (adjoint chord>δ_R) within enlarged hull number n≤C A0 δ_R^-2=O(log^{2k}R), since adjoint chord²≤C Wilson chord action. Associate each strong plaquette a basepoint x_p. Fix 0<α<β<1 with α M>2 for the fixed wide polynomial convolution exponent M>8 in actual global polar commutator source (e.g. α=1/3, β=2/3). Set r0=R^α, r1=R^β. For each p define a scalar real cutoff χ_p equal zero on B_{r0}(x_p), equal one outside B_{r1}(x_p), linearly increasing in log(1+distance) between radii (clip [0,1]). On raw lattice,
Σ_{x,μ}|χ_p(x+μ)−χ_p(x)|⁴ ≤ C [log(r1/r0)]^-4 Σ_{r0≲r≲r1}(1+r)^3(1+r)^-4 ≤ C(log R)^-3.
Take χ=∏_p χ_p, empty product1. Product difference and triangle yield
||dχ||_4 ≤ Σ_p ||dχ_p||_4 ≤ C n(log R)^-3/4,
so ||dχ||_4²≤C n²(log R)^-3/2=o(1) by k<3/8. No disjointness of holes needed. Removed set contained union B_{r1}, cardinal ≤C n r1⁴.

Set φ=χψ. Exact norm loss
||ψ−φ||² ≤ Σ_{removed}|ψ|² ≤ ||ψ||4² (C n r1⁴)^1/2 ≤ C E √n r1²=o(1),
using true kinetic upper R^-2 and β<1. Thus ||φ||=1−o(1). Compact support remains original cube. Covariant product rule and Hölder give
||d_A φ||₂ ≤ ||χ d_A ψ||₂ + C ||dχ||4 ||ψ||4 ≤(1+o)√E.
Its kinetic E_φ≤C E; Dirichlet lower E_φ≥c R^-2 yields E_φ≍E.

For actual exponential-local overlap kernel D, scalar commutator obeys
||[D,χ]ψ||₂ ≤ C ||dχ||4 ||ψ||4.
Proof: write kernel (χ(y)−χ(x))D(x,y); use nearest coordinate path between x,y of length O(dist), scalar telescoping, unitary-free absolute kernel bound Ce^-c dist. For each displacement and each step use Hölder in x between translated scalar gradient and translated ψ; sum exponential path length. Constants uniform finite lattice/AP, use shortest periodic paths. Consequently ||Dφ||≤||Dψ||+C||dχ||4||ψ||4=o(√E)=o(√E_φ). This is why kinetic upper matters: no claim Eφ comparable to E for arbitrary large original kinetic concentrated in removed holes.

## 2. Actual polar-to-naive quadratic defect is small on repaired φ

Use prior actual global weighted polar/doubler source: v_j(x) is sum of true local adjoint plaquette chord^j on fixed enlarged stencil, V_j its summable polynomial convolution exponent M>8, b_j=<φ,V_j φ>. Split weak faces (chord≤δ_R), strong faces in enlarged hull, and outside hull. Within local hull, ||v_1||_2≤C√A0 because chord²≤C Wilson action and fixed shifts, and convolution preserves ℓ². Thus
b_1^local ≤ C√A0 ||φ||4² ≤ C√A0 E_φ.
Weak b_2≤C δ_R b_1^local=o(E_φ). For all actual x where φ≠0, dist(x,p)≥r0 for every strong face p (minus fixed stencil harmless). Therefore V_2^strong(x)≤C r0^-M Σ_{p strong} chord_p²≤C A0 r0^-M, giving b_2^strong=o(R^-2)=o(E_φ) by αM>2. Outside enlarged buffered hull use bounded original admitted chord and distance cR: V_2^out(x)≤C R^{4−M}=o(R^-2). Hence b_2=o(E_φ) globally, despite original max cap unchanged.

Exact accepted global polar/doubler estimates with d=||Dφ|| yield
||Qφ||²≤C(d²+b_2)=o(E_φ),
Σ||centered second differences||²+Σ||W_μ φ||² ≤ C(d²+b_2+√b_2√E_φ)=o(E_φ),
and all forward second differences o(E_φ) by δ_μ=W_μ−∇_μ, bounded shifts and elementary commutators. Centered kinetic E_φ−o(E_φ). All actual gapped polar commutator/weighted Fourier doubler proofs are exactly the previously accepted global source; only b_2 estimate changed.

## 3. Sharp curvature and refined anchor interpolation unchanged

Actual centered naive Dirac square gives E_φ≤B(φ)+o(E_φ), B the real spin curvature form. Replacing shifted endpoint φ by anchor in four signed plaquette commutators costs C√b_2√E_φ=o(E_φ). Each actual adjoint plaquette skew is sin(2θ)L_n and symmetric remainder O(Wilson chord). The symmetric remainder paired with φ² is bounded C b_2 (small); use effective signed oriented Lie vector F_eff=sin(2θ)n in original t_a normalization. Clover average F_avg satisfies Σ|F_avg|²≤8 E_W exactly, four-corner Jensen. Sharp Weyl spin-color operator norm sqrt(8/3)|F_avg| (Kramers trace), hence
E_φ≤sqrt(8/3) sqrt(8 E_W) ||φ||4²+o(E_φ).
Thus E_φ=O(||φ||4²) under bounded A0.

Same literal accepted local anchor multilinear interpolation Ψ_k and scalar u=Σ hats φ_k|Ψ_k|. Loop/transport errors in gradients and slash have squared integrated bound CΣ v_2|φ|²+CΣ v_2|d_A φ|²≤C b_2=o(E_φ), using shifted pointwise |d_A φ|²≤C sum neighboring |φ|². Leading weighted gradient Jensen exact one per edge; actual Qφ and second differences yield slash defect o(E_φ). Refined spinor Kato algebra projection onto ker Clifford contraction gives coefficient3/4 plus slash error. Partition scalar anchor discrepancy is same weighted loop estimate. Therefore ∫|du|²≤(3/4+o)E_φ. L4 comparison: nonsharp covariant lattice Sobolev on forward differences and second differences gives Σ||δ_μ φ||4=o(√E_φ)=o(||φ||4). For vφ loop term, all local strong faces absent from any fixed stencil at nonzero φ because holes r0→∞; v≤Cδ_R there, so ||vφ||4≤Cδ_R||φ||4. Thus ||u||4≥(1−o)||φ||4. Exact sharp scalar continuum Sobolev yields (1−o)S4||φ||4²≤(3/4+o)E_φ, S4=4π√(2/3). Combine:
liminf E_W≥8π²/9.
No pointwise spread, no limiting vanishing max cap of original field; only scalar logarithmic holes around finite-energy strong faces and true low kinetic upper.

## 4. Physical class scope

For actual localized native low regular quartet on microcore raw R→∞ with strong physical leakage and genuine covariant kinetic E=O(R^-2), first compact cutoff equal one on core+buffer as in accepted B7 packet action proof. Its extra kinetic is controlled by ε/R and its original bounded kinetic; actual D residual o(1/R). The present argument removes spread cap. On polynomial R with R⁴ t_N²=o1, original strong action certificate threshold A0 chosen between 32π²/45 and 8π²/9. Existing joint actual strong-action + enlarged polynomial directional mass-box rank4 supplier under strong leakage ε=o(m) then yields same physical-rapid exclusion of this compact low-kinetic regular quartet. This does not assume or prove low kinetic upper for arbitrary D-low localized modes; thermal signed curvature can support larger E, and the cutoff might remove their dominant kinetic energy, so no generic spiky theorem. Original fixed cap is untouched, no numerical smallness retune. No sharp old D closure.