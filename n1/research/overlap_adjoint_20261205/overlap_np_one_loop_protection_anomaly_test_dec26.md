# Is the physical curvature-square Q coefficient protected at one loop?

Research-only, 26 December 2026 UTC. Distinct from user's holomorphic twist calculation. Inputs #946 exact conditional low-weight Ward identity; #953 current normalization/physical transformation packet on common selected hierarchy; previous untwisted conformal-anomaly Born benchmark and local/IR/source-restoration conditional proofs. No native interacting gauge integration, lattice-to-perturbative matching or NP numerical coefficient, no grade, no repository write.

## 1. A precise all-order conditional anomaly sum rule

Use inverse dotted raising (native Algebra lower epsilon blocks C^{-1}, upper matrix inverse); standard raw component square. q_-O++++=κ D, D=∂_+^dot J_{+dot+}, q+K+++=u O++++ with nonzero u, κ=4v/u, and #946 mixed two-point identity at separation x=r e4:

    C(r)=<K+++(x) J_{−dot−−}(0)> = −3v D_R(r),
    D_R(r)=<U++(x) R_{−dot−}(0)>.

Assume same continuum physical source hierarchy, projected rotation flux, exact local stress Ward with transverse b=e3 (σ(z)=2 z3), centered trace and appropriate contact extension, and vanishing outer stress boundary or explicit inclusion thereof. #953 physical current normalization Eq(1) fixes nested opposite-chirality flux coefficient exactly one on scalar bilinears with arbitrary allowed distant spectators; its proof explicitly avoids comparing two general dimension-four schemes. It does not by itself identify K/O across all generalized operators or full conformal local Ward. Thus use #946 and #953 together only after ensuring common normalization/matching and projected affine extension; see previous notes.

Define M(r;R)=<Ttrace(σ χ_R (1−endpoint cutoffs)) KJ> + <Θμν(vν∂μχ_R) KJ>, with shrinking endpoint cutoffs and centered product. This is compact-support identity from exact separated stress conservation. If projected rotation acts as geometric spin in Hilbert-space reader, K3 differential on C = r(Σ^K_34−Σ^J_34)C = −2 i r C. Therefore

    M(r;R) = −2 i r C = 6 i r v D_R = (3/2) i r u κ D_R,
    κ = 2 M(r;R)/(3 i r u D_R).

If exact stress outer flux vanishes as R→∞, M is the integrated trace moment. No need assume that global NP property for finite compact test: measure both terms of M. Local quadratic and weighted trace endpoint powers a^{3/10−ε} derived from old cluster Prop1 under source normalization, but projected K affine flux and actual point/smear matching remain conditions. Native #880 Eq(2) identifies centered trace with +(3/π²) P_N in each selected fixed physical box, separated words; use it in compact annuli if same source hierarchy. It does not prove full four-space NP outer decay. Centered contacts and cutoff order matter.

In any canonical coupling prescription in which the physical trace identity takes the form Ttrace=−β(g)/(2g) L_can with L_can the specified renormalized action insertion reducing to Fcan_{μν}² at tree, plus controlled EOM/BRST/virial terms, set (if boundary vanishes and other terms removed or included in L)

    H(g,r) = ∫ d⁴z 2z3 <L_can(z) K+++(r e4) J_{−dot−−}(0)>_c /(i r u D_R(r)).
    κ/g² = −β(g)/(3g³) H(g,r).             (A)

The sign is Euclidean T convention fixed by translation flux +∂. In raw native tree normalization u=1/2, D_R=−12/(π⁴r⁷), Born moment ∫2z3<Fcan² KJ>=−48i/(π⁴r⁶), so H→8. This recovers prospective physical one-loop κ/g²=C_A/(2π²), SU2 1/π² (raw component square, not fundamental trace). This formula is not an all-order perturbative or NP proof by itself; H is an independent interacting physical form factor. If nonzero virial total derivative exists, do not discard its weighted moment: ∫σ ∂V=−∫∂σ V plus boundary. Pure SYM only physical dim3 vector is axial R; in CP-invariant θ=0 sector its divergence is CP-odd and cannot enter CP-even trace, but do not silently assume selected vacuum CP invariance. Alternatively use actual #880 compact trace-action identity and account all terms directly.

If conformal fixed-point sector has Ttrace=0 at separated points, conformal Ward with projected contact and vanishing boundary gives M=0 ⇒ C=0 ⇒ κ=0 when u,D_R nonzero. This is a genuine conditional structural constraint (not claim pure SYM has nontrivial fixed point). More generally (A) exhibits β times an interacting response if trace identity and H bounds hold, not an anomaly coefficient alone.

## 2. Exact NSVZ cancellation test

Arkani-Hamed–Murayama, hep-th/9707133 Eqs.(2.9)–(2.12), https://arxiv.org/pdf/hep-th/9707133 : real holomorphic Wilsonian inverse coupling τ_h^{-1} (notation here simply 1/g_h²) and canonical g_c satisfy

    Re(1/g_h²) = 1/g_c² + (C_A/(8π²)) log g_c²,
    d Re(1/g_h²)/d ln μ = 3 C_A/(8π²),
    β_c(g_c) = −3 C_A g_c³/[16π²(1−C_A g_c²/(8π²))].

This is a Wilsonian cutoff/rescaling-Jacobian relation in a declared scheme (authors explicitly distinguish 1PI infrared effects), not arbitrary physical MOM g. The log relation is not an ordinary analytic finite redefinition around g=0. In the NSVZ canonical scheme, assuming matched physical trace and source normalization of (A), exact κ/g_c²=C_A/(2π²) is **equivalent to**

    H(g_c,r) = 8(1−C_A g_c²/(8π²)).        (B)

Thus the required protection is an exact dynamical cancellation of the NSVZ denominator by a normalized mixed K–J action response. Beta exactness or known anomaly multiplet does not imply (B). If using an independent physical g_R, replace β_c by β_R in (A); criterion becomes H(g_R,r)=−3 g_R³ κ_1/β_R, κ_1 fixed by leading raw reader and calibrated G=1. Do not assume physical running witness identifies exact NSVZ scheme.

Yonekura, arXiv:1202.1514 §4 Eqs.(33)–(40), https://arxiv.org/pdf/1202.1514 : precise resolution of pure-gauge trace anomaly puzzle with N=4 mass regulator. Preferred scalar [W^αW_α]_R=W^αW_α+̄D²K (Eq36) has topologically fixed overall normalization (F∧F part) but permits divergence/contact additions. In holomorphic mass-regulator scheme trace coefficient one-loop Eq37, modulo EOM and virial ∂j_V. In NSVZ regulator mass scheme QAP insertion ∂L/∂g^{-2} includes regulator-mass derivatives; after decoupling Eq40 gives (1−C_A g²/(8π²))×[W²]_R spin-zero chiral action insertion. This is the cancellation of denominator in **trace operator coefficient** when expressed in topologically fixed scalar normalization. It does not establish the normalized scalar matrix element with K,J is constant. In our H test it simply moves the same (1−s) factor into L_can, so (B) is equivalent to a new constancy condition on the remaining normalized topological-scalar mixed moment after including field rescalings. The paper itself highlights DRED evanescent ambiguity and distinctions of integrated topological identity vs local contact. A bare replacement of canonical F² by topologically normalized W² without corresponding source conversion is erroneous.

Other primary sources: Shifman–Vainshtein anomaly puzzle Wilson operator expansion, https://inspirehep.net/literature/229240 ; Yonekura arXiv:1004.1296 for generalized anomaly multiplet (matter extensions); Dine et al arXiv:1104.0461 on infinitely many coupling schemes and infrared instanton subtlety, not a demonstration of a correction in our channel. Do not assert one-loop Wilsonian coupling formula for exact finite-volume MOM coupling or arbitrary NP family.

## 3. Why AB/FZ does not constrain H or fix normalization

FZ scalar anomaly superfield X∝Tr W^αW_α carries scalar Lorentz type; real R-supercurrent has trace, gamma trace, divergence descendants. Topological normalization of scalar [W²]_R via its pseudoscalar F∧F component is absent for spin(2,0) O. Indeed Tr W_(α W_β)=0 by graded cyclic trace at classical local polynomial level. A representative for highest curvature spin2 is the lowest component of Tr[(∇_+W_+)²], not a chiral scalar F-term: covariant superspace {bar∇_dot,∇_+}∝∇_{+dot}, bar∇W=0, so bar∇(∇_+W_+)∝∇_{+dot}W_+ generally nonzero. Pure selected q closure is weaker than full antichiral superspace chirality and does not impose holomorphy in τ on normalized physical O or mixed H. Thus no standard holomorphic Wilsonian F-term nonrenormalization applies to this spinful local action coefficient. Even if selecting a cohomologous twisted class, physical representative/source matching is needed.

Adler–Bardeen fixes integrated/net topological normalization. Weighted anomaly moment is different: ∫2z3 ∂·R KJ=−2∫R_3 KJ plus endpoints/boundary, not determined by total chiral charge or unweighted index. The mixed KJ and RR curl are neutral at massless finite cutoff under centered grading, so nonzero net-index harmonics vanish; index-zero nonperturbative effects remain unrestricted. Anomaly matching constrains anomaly coefficient/all-order Ward form, not neutral transverse form factors, nor their behavior across vacua. Prior fixed-N positive flat topological fugacity T_8 concerns charged mass-response, not neutral κ. Do not infer NP corrections or absence from NSVZ or instanton/AB saturation.

## 4. Exact normalization no-go and RG restrictions

At each fixed scale and g, arbitrary nonzero finite scalar O'=f(g) O preserves all physical operator Ward and anomaly identities (with O source inversely changed); u'=u/f, κ'=f κ, v unchanged if K fixed. No change to q,J,R,T, beta, axial anomaly or topology. Thus any proposed scheme-independent theorem “κ exactly one-loop” is false as a consequence of Ward/anomaly identities alone: even f=1+c g² changes higher perturbative coefficients while matching tree and one-loop; if allowed, f=1+c exp(−A/g²) leaves all formal perturbative coefficients and changes a flat term. A formal analytic f can enforce κ/g² constant order-by-order whenever κ begins nonzero g², by taking formal inverse series, so exactness in such an adapted scheme is merely definition. A fixed external source/MOM normalization makes the question meaningful, but still dynamical.

Local Callan–Symanzik on common physical source line, scale-independent q,J,R, D_RG O=−γ_O O, D_RG K=−γ_K K, D_RG=μ∂μ+β∂g along trajectory:
    D_RG ln u=−γ_K+γ_O, D_RG ln v=−γ_K, D_RG ln κ=−γ_O.
Then D_RG ln(κ/g²)=−γ_O−2β/g. Exact scaling plus nonzero reference calibration iff γ_O=−2β/g. Supermultiplet descent qK mixes O and U with running coefficients; no implication γ_O=0 or this identity from current conservation. Earlier MS transversity arithmetic (np-coefficient-rg-dec27.md) gives γ_O=6C_A a+16 C_A² a² versus −2β/g=6C_A a+12 C_A² a², a=g²/(16π²), conditional dimensional-regulator source matching. Hence fixed MS normalization with Ward q/J gives formal κ/g²=κ_1(1+(2C_A/3)a+...), falsifying exactness in that *declared* MS scheme if the physical source and Ward restoration satisfy matching. Finite O→(1−2C_A a/3)O cancels it. DRED or another physical MOM could differ; cannot promote this to NP or universal discrepancy.

## 5. Concrete common physical reader test

Choose a single fixed physical coupling g_R from independent running witness with declared finite calibration, common current/charge from #953, and O normalization by separated positive norm: S(r)=r⁸||O(h_r)Ω||² in fixed reference normalization, h_r=r^-4 h(·/r). Define O_MOM(r)=sqrt(S_free)/sqrt(S(r)) O (S_free fixed raw reader free norm for h, retaining leading ζ=1; if use unit norm adjust κ_1 accordingly). Determine u from exact q+K to O_MOM shell projection and v from C/D_R, all in same physical hierarchy; no need use anomaly or global boundary for direct κ test:

    κ_MOM(r)/g_R² = −4 C(r)/(3 u(r) D_R(r) g_R²).

For two distinct scales r independently evaluate this ratio (or smeared profiles with correctly normalized Clebsch/nonzero denominators). Exact equality to κ_1 for all scales is the claim. A difference proves failure of exact one-loop scaling in this fixed convention, not by itself a flat NP effect. Previous no-extra mixed data criterion g_R^4 S(r) constancy remains valid once nonzero reference κ fixed and q,J kept invariant; same histories and positivity required.

In parallel local compact trace test:
    X_R(r)=2[trace moment with σ, Θ(v∂χ_R) outer] /(3 i r u(r) D_R(r) g_R²),
use #880 plaquette action trace at fixed box where hypotheses met and common marked histories. Compare X_R to direct κ/g_R²; equality tests projected local conformal Ward/boundary control. When outer term can be dropped and canonical NSVZ trace action insertion separately matched, compute H(r,g_R) and test H/(1−C_A g_R²/(8π²))=8. This is specifically a test of a dynamical normalized trace response, not merely the known anomaly factor. Smeared readers avoid invoking pointwise distributions without smoothness; use corresponding exact angular/time profiles rather than substitute point free number8 into unrelated smearing.

To claim genuine beyond-all-orders difference after exact normalization, need equal all-order asymptotics plus a nonzero flat residual between independently defined exact readers (or specified resummation), as in np-beyond-all-orders-reader-dec27.md. Arbitrary θ-neutral e^{-A/g²} terms remain compatible with all present data. No grade or GitHub write.
