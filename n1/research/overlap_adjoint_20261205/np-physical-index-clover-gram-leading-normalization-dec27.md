# Same-history physical pseudoscalar Gram and weak leading normalization

OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Research-only, no grade or remote writes. Exact source pins: Algebra `overlap_supercharge_algebra_dec25.md` 5d6e73239bb2937d3225e85794f27910c7446791 Theorem 3, (18), Corollary 2 (41); Running `overlap_running_witness_dec25.md` fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 (17),(19),(20)–(23); Schedule short distance 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 Theorem1 (9), §6 (29)–(30), Maxwell covariance factor four in color basis; Fields 62a24320746e84e9a011578754baed6f9886bbbd (1)–(5); Center index 2d17682fdcb527df320e3797973cdd1b4a13802c §4; #1000 exact original global anomaly proof 812e1788ee8f287eb16cfc51886895893d9f2152 Theorems1–4 and independent repair. Companions `np-quaternionic-real-original-physical-quotient-dec27.md`, `np-literal-density-clover-finite-obstruction-physical-line-dec27.md` and `np-actual-centered-axial-current-leading-physical-bridge-dec27.md`. Three essential antecedents: (i) native original common local quotient and short-distance theorem, (ii) my proposed transported independent K-real orientation projector and its mixed-column proof, (iii) my proposed leading microscopic Ward bridge identifying literal ν_phys with D=∂·R on separated fixed-reference sources. The latter two await independent acceptance. Under (i),(ii), the following exact Gram relation for D and projected normalized clover C_q is a physical local-quotient statement without requiring (iii); using it for literal ν additionally needs (iii).

## 1. Exact free topological normalization in the donor color basis

Insertions `overlap_division_insertions_dec24.md` 580320f6fd4bbbce6466c0472710532b7ed59b82 §1 explicitly fixes the original color basis and bare g=2/√β. Use T^a=−i σ_a/2 with Tr_fund(T^aT^b)=−δ^{ab}/2 and Tr_ad(T^aT^b)=−2δ^{ab}. Write the gauge curvature two-form F=Σ_{μ<ν}F^a_{μν}T^a dx^μ∧dx^ν. Define
   B(F)=Σ_a(F^a_{12}F^a_{34}−F^a_{13}F^a_{24}+F^a_{14}F^a_{23}),
   Q0(F)=s B(F)/(2π²), s=±1 fixed by the actual native chirality grading.
Indeed p1 of the oriented real adjoint three-plane is −Tr_ad(F∧F)/(8π²)=B(F)d⁴x/(2π²), and the continuum flat torus Dirac index is its signed integral (Center index §4). This normalizes **the index ν**, not ν/4 (usual instanton number, with the same convention). On the explicit diagonal fundamental flux m,k, donor components in the third color have magnitude 2θ in each plane and give Σ Q0=s8mk, in agreement with the exact index. This avoids a factor four ambiguity. Here F in Q0 refers to the canonically defined free Maxwell curvature of the √β gauge coordinates used in Schedule short distance. A smooth actual connection's physical curvature on those coordinates is F/√β at leading symbol. Hence the smooth classical expected coefficient of Q0 in microscopic dimensionless ν is 1/β, not g² itself; g²=4/β in the usual fundamental normalization.

In this color basis the free Maxwell covariance has factor four relative to the standard unit A action (Schedule short distance §6 explicit; old Short distance d15ad761d9ce7ffdf0b246d21c0c47e56441c27b (4)). At separated points
   ⟨A_μ^a(x)A_ν^b(0)⟩=δ^{ab}δ_{μν}/(π² |x|²)
up to a longitudinal gauge term annihilated by the two curls. Compute curvature covariance by ∂_x=-∂_0 on the scalar kernel:
   ⟨F_{μν}^a(x)F_{ρσ}^b(0)⟩
   = δ^{ab}(-δ_{νσ}∂_μ∂_ρ+δ_{νρ}∂_μ∂_σ+δ_{μσ}∂_ν∂_ρ−δ_{μρ}∂_ν∂_σ) (1/(π²|x|²)).
At x=re4 it is diagonal on the six independent two-form components; spatial ones give +4/(π²r⁴), those containing time give −4/(π²r⁴). Indeed transverse ∂_i² r^-2=−2r^-4, longitudinal ∂_4² r^-2=6r^-4. Each of the three disjoint pair products in B has one spatial and one time component. They have zero cross contractions at this x, and each same pair has one Wick pairing, not two, since its two component labels differ. Summing 3 colors and 3 pair products gives
   ⟨B(F(x))B(F(0))⟩_0=−144/(π⁴ r⁸),
   ⟨Q0(x)Q0(0)⟩_0=−36/(π⁸ r⁸).
O(4) invariance extends to all separated x. The sign s disappears only from this two-point normalization; it must stay when extracting a signed amplitude. Because Q0 is real orientation-odd, Θ Q0(f)=−Q0(θf) on real profiles, so the reflected norm coefficient is +36/π⁸, not negative. No factor from a Dirac doublet or additional gluino enters this pure gauge Wick computation.

## 2. Actual high-q normalized clover and exact rank-one Gram

In the original local quotient let T_q denote normalization (9) of Schedule short distance, including original profile derivative slots and fixed reference transport. Let v_Q0 be the above free polynomial coordinate, and P_phys the linear neutral proper-scalar orientation-odd character projector obtained in my K note. Define a real clover representative at sufficiently high fixed interior q by
   C_q=½(1+K_phys) P_phys T_q v_Q0.
This is a finite fixed linear combination of original renormalized common fields. If original stencils were already compatible with this symmetry the projections are redundant. The prior mixed-column proof shows in normalized quotient coordinates the projector tends to the free one, and K_q→K_0. Hence C_q is asymptotic to v_Q0 in the normalized q basis and nonzero for large q. No new bare trajectory or finite fitting scheme is substituted. Do not read this as convergence of the unnormalized bare lattice clover at fixed q.

Let D=∂·R=(X_an−bar X_an)/3 (notation X_an for the anomaly scalar, not a gluino letter), with Algebra (18). If need a real orientation phase, choose it using the literal Ward identity; then D is real orientation odd under K_phys and nonzero by Algebra (18), (41). The actual common quotient has exactly one such line. Therefore, for each sufficiently high q, a unique nonzero real c_q exists such that D=c_q C_q modulo separated null insertions. All following pairings are then in the SAME actual selected state, same fixed physical reference, and same hierarchy, not ratio of unrelated fits.

Take f≥0, smooth, compactly supported in an open unit half-ball at positive distance from the reflection plane; f≠0. Write f_q(x)=f((x−z_q)/a_q), z_q on a common allowed reflected plane, and θf_q its mirror profile. Define
   I8(f)=∫dx dy f(θx) f(y) |x−y|^-8>0
with x,y in the two disjoint unit half-ball supports. Denote the actual reflected Gram matrix
   G_UV(q;f)=ω(Θ U(f_q) V(f_q)),  U,V∈{C_q,D}.
Then G_CC>0 for all large q by the free limit, G_CD real, and exactly
   G_CD=c_q G_CC,   G_DD=c_q² G_CC,   G_CD²=G_CC G_DD.
Consequently c_q=G_CD/G_CC (signed) is independent of the choice of any detecting profile f, and also =G_DD/G_CD where denominator nonzero. This is a concrete common-history normalization readout. Reflection positivity alone gives |c_q|=sqrt(G_DD/G_CC), not its sign. The rank-one determinant is a useful stringent consistency test on any independent local regulator computation; it does not apply to arbitrary coincident products without additional contact matching.

## 3. Strongest weak-leading magnitude supplied by actual anomaly theorem

Set t_q=log(1/a_q) as physical engineering logarithm (changing the fixed length unit only adds a constant and does not affect limits). Schedule short distance (9) and §1 imply G_CC(q;f)→36 I8(f)/π⁸. Algebra Corollary2 (41) gives for actual physical X_an, bar X_an
   t_q² ω(X_an bar X_an; (θf⊗f)_{a_q})→ 96 r_J rbar_J b I8(f),
   t_q² ω(X_an X_an; ...)→0,   t_q² ω(bar X_an bar X_an; ...)→0.
Here b is the positive constant denoted by mathfrak b in Running (22), same native charged normalization of φ/barφ; r_J,rbar_J are Algebra Theorem2 constants, not the physical distance or running coupling. Symmetric separated even products give the same limit for bar X_an X_an. Because D=(X_an−bar X_an)/3 and Θ D(f_q)=−D(θf_q),
   t_q² G_DD(q;f)→(192/9) r_J rbar_J b I8(f)=(64/3) r_J rbar_J b I8(f).
The minus of the cross term in the unreflected D pair cancels the pseudoscalar reflection sign. Positivity and Theorem3 nonzero imply r_J rbar_J b is positive real in this physical phase convention. This conclusion does not choose either individual r constant. Running (17) gives β_q/t_q→3/π², with same older/native reference on the common history as needed for anomaly formula. If using a new variable-rate auxiliary β instead, the slope is the same when the pinned common running trajectory identifies its leading physical scale; using β_old from Running (17) is sufficient here.

Combining the limits with exact Gram rank one gives
   t_q |c_q| → (4π⁴/(3√3)) sqrt(r_J rbar_J b),
   β_q |c_q| → (4π²/√3) sqrt(r_J rbar_J b).
These are nonzero, profile-independent, actual leading magnitude conditions (conditional on transported orientation line and, for literal ν, the leading Ward equality). In particular the free-normalized clover projection cannot be made into literal ν simply by an order-zero normalization: its anomaly amplitude is of relative order β^-1, not zero. Equivalently for g_q²=4/β_q,
   |c_q|/g_q² → (π²/√3) sqrt(r_J rbar_J b).
If a canonical same-history comparison proves the classical/one-loop local index coefficient in these units, it predicts β_q c_q→+1 for the grading-matched s (because microscopic ν smooth gauge symbol is Q0/β). Its **magnitude** is then equivalent to the explicit invariant
   r_J rbar_J b = 3/(16π⁴).
This is a testable normalization equation, not a derived numerical value. The physical mixed Gram sign remains to be computed; taking a positive square root would erase the orientation s. Current results cannot prove even this magnitude equals the one-loop number, much less any finite weak coefficient or nonperturbative flat correction. If c_q is determined for a specific scheme by comparison, its exact signed value at each q is the mixed ratio in §2, and dependence on q reflects the running definition of the gauge-normalized C_q rather than a contradiction of fixed local D.

## 4. Topological phase and geometric cohomology do not settle this equation

The global phase law is exp(iθ ν/4), and exact selection of charge sectors follows from ν total index, without pointwise division. The signed p1 density q_geo obtained by Center index §4 on the refined smooth bundle has exactly the same total ν. Local variation identity for ν−q_geo in my earlier note §2 follows from zero sum of every link variation, with local routing if its derivatives have the required exponential bounds. This comparison concerns the gauge link dependence and the constant-profile topological class. It is not a proof of renormalized q_geo as an admissible complete Marked source, nor of an exact local divergence to the actual clover: the explicit small index-zero Abelian configuration gives nonzero Σ q_cl with zero Σν, so no such finite identity is possible.

At continuum level, adding α∂·R to a pseudoscalar prescription preserves real orientation, all gauge symmetries and the integrated constant profile whenever the derivative is defined by −R(dF). In a completed product prescription with exact summation by parts, the added term is identically zero at F=1 even next to charged spectators; its local coincident terms otherwise change with the prescription. Therefore both the fixed topological θ phase and the index-sector charge selection remain exactly unchanged by the shift. This is not an assertion that arbitrary shifts of the *already fixed literal ν* preserve its **local** Ward equation: there ν(F)=I_F+δ_F fixes a specific local representative, so shifting ν alone would change the equation. It is an underdetermination of the independent clover/geometric local source matching by global data. Likewise fine-to-coarse literal ν transgression preserves the zero-profile branch while producing derivative profiles; knowing its total is not knowing the projection onto the physical axial current. The actual gauge-only bare nature of the two densities does not prohibit fermion-bilinear derivative mixing generated by the real interacting Marked integrations. Hence θ ambiguity does not give an independent equation for r_J rbar_J b or c_q, and no direct finite cohomology shortcut can recover the one-loop number.

Signed OpenAI Dot /root/944_ward_math.