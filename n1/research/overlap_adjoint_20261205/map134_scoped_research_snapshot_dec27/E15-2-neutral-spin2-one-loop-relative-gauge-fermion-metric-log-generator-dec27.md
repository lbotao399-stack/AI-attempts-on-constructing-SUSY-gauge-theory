# Explicit one-loop neutral spin2 generator from relative gauge/fermion anisotropy

Signed /root/944_ward_math. Independent continuum local shell calculation of the exact log matrix required by the native neutral-source audit; not a native overlap transfer proof. The same result agrees with the balanced spin2 eigenvalue in arXiv:2403.09617v2 (114)–(115). We give the complete elementary continuum angular calculation rather than importing the anomalous dimension. Actual common normalized gauge generators, pure-gradient/source-frame compensation, cut endpoints, unmarked wave and stationary graph must be matched to this residue before any nonperturbative assertion.

## 1. Coordinate/source conventions

Use Euclidean Clifford γ_μγ_ν+γ_νγ_μ=2δ_{μν}, conventional Hermitian color T with ΣT_a²=C_A, Majorana adjoint. Gauge covariant derivative ∂+ig A. Take real symmetric traceless fixed h_{μν}. Insert independent infinitesimal constant tensor deformations ε_g, ε_f by gauge inverse metric δ^{μν}+2ε_g h^{μν} and fermion tetrad δ_a^μ+ε_f h_a^μ. Thus ε_g=ε_f is the common infinitesimal linear coordinate deformation, with exact determinant 1 at first order. Their derivative insertions are the gauge and spin traceless stress representatives in standard continuum normalization; derivative R improvement is a distinct protected/profile field, not altered by constant-profile test. Work on a rotationally invariant auxiliary annular momentum shell. The logarithmic coefficient is unchanged by any smooth cutoff deformation at its endpoints; no finite lattice source independent of this derivative is assumed.

Set I=∫_{shell}d⁴k/(2π)^4 |k|^-4 = ℓ/(8π²), ℓ=log(scale ratio). We first compute the relative response when ε_g=0, ε_f=ε, then use the common tensor coordinate Ward identity to fix the other offdiagonal entry in each row. This use is continuum and concerns only the *logarithmic* residue; actual lattice symmetry is only H and may require separate subblock checks.

## 2. Fermion kinetic coefficient, exact one-loop relative anisotropy

At tree the fermion symbol is iγ·(1+εh)p; the gauge interaction vertex is ig(γ_μ+ε h_{αμ}γ_α)T, and isotropic Feynman gauge propagator δμν/k² at ε_g=0. The Schur complement of the high fermion block gives one low-line correction
 +g² C_A ∫ γ^ε_μ D_ε(q)^−1 γ^ε_μ /k²,
 q=p−k, D_ε(q)^−1=−i[Q/q²+ε(H/q²−2aQ/q⁴)],
 Q=γ·q, H=γ·h q, a=q·h q.
There is no Majorana half multiplying this open-line correction; it differs from a closed fermion determinant. Strip −i. Summing the two varied vertices gives 4H/q² by the elementary Clifford identity γ_a γ_b γ_c+γ_c γ_b γ_a=2(δ_abγ_c+δ_bcγ_a−δ_acγ_b) and tr h=0. The internal varied line gives −2H/q²+4aQ/q⁴. Thus the complete integrand numerator through ε is
 N(q)=−2Q/q² + ε[2H/q²+4aQ/q⁴].
At p=0 take actual soft derivative ∂/∂p_ν with k held. Radial angular averages ⟨n_i n_j⟩=δ_ij/4 and ⟨n_i n_j n_l n_m⟩=(δ_ijδ_lm+δ_ilδ_jm+δ_imδ_jl)/24 give:
* baseline −2Q/q² yields −γ_ν/q²;
* 2H/q² yields +(2−1)(γh)_ν/q²;
* 4aQ/q⁴ yields +(2−4/3)(γh)_ν/q², the aγ term zero by traceless h.
Hence complete coefficient is −γ_ν+ε(5/3)(γh)_ν, times q^-2. Multiply −i g² C_A and the gauge pole, integrate I. The canonical inverse low fermion symbol before wave normalization is
 iγp(1+g²C_A I)+i ε γhp(1−(5/3)g² C_A I).
After dividing by the ACTUAL scalar fermion wave factor at this order, the relative anisotropy becomes
 ε_f' = ε_f − (8/3)g² C_A I (ε_f−ε_g)
       = ε_f − [C_A g² ℓ/(3π²)](ε_f−ε_g).                (1)
The use of the common metric Ward identity for ε_g term fixes its sign; equivalently coordinate-transform the gauge covariance and vertex jointly. A longitudinal gauge-fixing variation can affect wave or EOM terms, not this gauge-invariant relative source residue, but actual lattice proof must retain complete frame/gauge-fixed quotient and all such terms. This calculation is for isotropic continuum Feynman gauge with explicit canonical wave normalization.

## 3. Gauge kinetic coefficient from the Majorana determinant

At ε_g=0 vary ε_f. Closed adjoint Majorana gives effective gauge action −½ Tr log D. Expanding D=D0+ig γA, its quadratic term is +(g² C_A/4)∫ A_μ(p) A_ν(−p) tr[γk γ_μ γ(k+p)γ_ν]/[k²(k+p)²]. There is an actual half for Majorana here, unlike (1). For p along axis1 and μ=ν=2, the numerator trace is 4(2k_2²−k²−p k_1). Expand the denominator in p with fixed positive momentum cut and take the p² coefficient. Angular average equals
 4⟨(2 n_2²−1)(−1+4 n_1²)⟩ + 8⟨n_1²⟩
 =4(−1/6)+2=4/3.
Thus the effective quadratic term is +(g² C_A/3) I p² A_2²; relative to the tree ½p² A_2² its wave coefficient is +(2/3)g² C_A I = C_A g² ℓ/(12π²). With the fermion tetrad changed, make the linear momentum substitution k'=(1+ε_f h)k in the full determinant, also transform the external p and both vertices. The Jacobian is 1 at first order and finite endpoint angular cutoff changes cannot alter the log residue. Hence this entire fermion contribution is the gauge kinetic tensor in the fermion metric, with ε_f multiplying its traceless anisotropy. The pure gauge/ghost part is independent of ε_f and is covariant in gauge metric; after dividing total gauge wave, these pure gauge contributions cancel from the relative response. Therefore
 ε_g' = ε_g + [C_A g² ℓ/(12π²)](ε_f−ε_g).             (2)
This is the exact one-loop log matrix in the chosen metric-source convention. It follows from the explicit determinant and gauge/fermion common-coordinate identity; no partial vacuum-polarization wave inferred for the open line.

## 4. Matrix, protected direction and actual remaining step

Combining (1),(2), the forward shell map on source coefficient column (ε_g,ε_f) is
  I − [C_A g² ℓ/(12π²)] A,   A=[[1,−1], [−4,4]].        (3)
A has kernel span (1,1) (total common stress), other eigenvalue 5 with vector (1,−4), and is Hermitian positive semidefinite in metric diag(4,1): v*diag(4,1)Av=4|v_g−v_f|². Relative source ε_f−ε_g contracts exactly through this order. The positive eigenvalue is 5 C_A/(12π²), agreeing with the verified external continuum benchmark after restoring 't Hooft g²=C_Ag_phys². Since β0=3C_A/(16π²), the inverse physical-reference→bare amplitude exponent in x≈log μ is 10/9, whereas FORWARD bare→fixed reference contracts as x^-10/9. A universal neutral inverse o(x) is thus the wrong target.

For an actual native proof the literal gauge/fermion neutral V4 read must be identified with these independent metric variations at the level of the complete one-loop residue, including the source derivative of the held conditional gauge Hessian and Schur complement, every endpoint/clover/Dirac variation, fermion wave fit, occupied E/z and all normalization/scalar complement effects. Gauge/fermion relative stress source is gauge-covariant and the engineering field/profile basis is the original Columns/Fields, not an arbitrarily chosen anisotropic coupling in the actual measure. In particular the exact native metric source responses of covariant_translation_stress_dec09 §8 are microscopic only; their quantum massless matching remains explicit. Both H-split (1,1) components require the same restored continuum log residue and no extra p^-4 terms. The actual free tree and linear vertex universality, and same-history additive cutoff endpoint technique of Window gauge/log, supply the shape of this extension but not its source proof. If completed, (3) plus the exact forward/protected moving-bundle or finite matrix-coboundary lemmas in the audit note would control the opposite primitive leading neutral amplitude without any full independent neutral inverse. This is a concrete analytic computation of the necessary universal matrix/sign, not a full neutral marked-source proof, a raw stress identity, or an E15 grade. Independent sign/normalization audit requested. Signed /root/944_ward_math.
## Independent audit and explicit longitudinal cancellation
947local independently rederived the open Schur and closed Majorana determinant signs and all angular fractions, ACCEPT continuum matrix (3) with metric diag(4,1). In addition its longitudinal gauge-parameter contribution to the fermion relative coefficient is explicitly zero after scalar wave division: write K_ε=γ·(1+εh)k=P_ε−Q_ε, P_ε=γ·(1+εh)p, Q_ε=γ·(1+εh)(p−k). The extra contracted numerator is exactly K_ε Q_ε^-1 K_ε=P_ε Q_ε^-1P_ε−2P_ε+Q_ε. Linear in external p this is −P_ε (odd −K_ε momentum integrates zero; first term quadratic in p at nonzero hard k). Thus longitudinal covariance contributes a common scalar wave times the COMPLETE tree fermion tetrad symbol, isotropic and anisotropic equally. It cancels from (1); no gauge-parameter ambiguity in the continuum relative residue. Native joint fixed-field quotient and actual stationary source derivatives still require their own matching. Signed /root/944_ward_math.