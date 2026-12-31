# A physical dense-rough marginal suppression bound, not a conditional mixing theorem

Issue #143 / draft PR #208, parent W5 (Issue #119), C15. Human operator Renko6626; OpenAI ChatGPT Dot. Independent analytic derivation by astra_referee, bare direct odd-L Wilson–Majorana step; preceding science head 42b6a249b3a3b2b3a58d07ca67a12e00f1f243f9. Use the original October source `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, especially `YM/RG/Patch.lean`, `YM/RG/Block.lean`, `YM/Wilson/Law.lean`, `YM/Gauge/MatrixGroup.lean`, and `YM/RG/Masks.lean`. Actual physical fermion input: W5 `odd_ratio_and_complex_tube.md@a901387556ac578738baa8c5e0c5360bcc865656` (7),(10)–(13),(20), W5 `operator/open_covariance_supplier.md` (11) on the same pin. No edited regulator, blanket reweighting or assumed modified-body lawful Rep.

**Claim.** At fixed actual odd L≥3, predictor order J, positive penalty p, strictly positive branch cutoffs, and bare mass |m|≤γ=2/[L³(L²−1)], assume the original `Patch.Branches` receipt and compatible torus periods larger than the local boxes below. Fix a deep threshold τ₀>0 (τ₀≤2) and density δ>0. For the actual real compact coarse event on which at least δ times the number of coarse sites of its oriented plaquettes have chord ≥τ₀, the tagged **joint** Wilson/noise energy is bounded below by a positive constant times this face count. Consequently its *global* normalized scalar coarse probability, and its integrated absolute canonical source-weighted unnormalized marginal divided by the same full scalar partition, are exponentially suppressed in β times the number of coarse sites at sufficiently large β, with explicit dependence on the remaining compactness constant. This is a statement about the actual global coarse marginal. It does not prove any fixed-V conditional connected decay, normalize a rough sector by its own small denominator, prove a phase transition, or meet the original C15/#143 acceptance. Sections 1–5 initially use fixed τ₀; §6 gives an explicit quadratic threshold gap and the actual moving-threshold consequence at fixed L,J,p. No uniformity across changing L,J,p is claimed.

## 1. Exact physical law, no tag division

Let N=number of coarse sites, N_f=L⁴N; there are 4N coarse positive-axis bonds and 6N coarse oriented faces. Let m be any mass in the full stated signed window. `Wilson.energy` is the sum over the original oriented positive-axis faces (i<j), with `G.price` and no extra volume/half-face factor; `Wilson.bare=exp(-β energy)`. Write ℓ(U,t) for the actual joint site/bond tag likelihood, P(U,t) for `StepData.prediction`. Under `Branches`, `StepData.likelihood_pos/chosen` prove ℓ≥0 and ∑_tℓ=1, including zero-likelihood tags. Set

    H(U,V,t)=∑_{fine f} price(U_f)+p∑_{coarse b} price(V_b P_b(U,t)^−1),
    z_p(β)=∫exp(−βp price(g)) dprobHaar(g)>0,
    A_m(U)=L^(-6N) Pf(C_f M)/Pf(C_f),   M=D_W(m)+Q^TQ.

The actual positive bare coarse scalar marginal density against probability coarse Haar is

    Z(V)=z_p(β)^(-4N) ∫ dHaar(U) A_m(U) ∑_t ℓ(U,t)e^(−βH(U,V,t)).

All comparisons keep the same factor z_p^(-4N) and the same A_m; no division by ℓ. `MatrixGroup.lean` has price(u)=1−Re tr(u)/2 for defining SU2 and chord²=2 price. Real price≥0 and vanishes exactly at identity. By W5 (11)–(13), Re M≥γ and ||M||<10, Pf ratio positive, squared equal det M. For any vector ||Mψ||≥γ||ψ|| by Cauchy and accretivity. In dimension 12N_f all singular values lie in [γ,10], giving the volume-explicit bounds

    F_min=L^(-6N)γ^(6N_f) ≤ A_m(U) ≤ L^(-6N)10^(6N_f)=F_max.       (1)

These hold for every compact U, uniformly in m and all admissible volumes. The measure used below is probability fine Haar × probability coarse Haar and the actual tag probability at U; no independence of the posterior is asserted.

## 2. The local energy gap on one deep face: actual frame and predictor continuity only near flatness

For each coarse face F=(X;μ,ν), μ<ν, let K_F be the lifted fine cube of integer-coordinate max radius R=(J+4)L about the fine root embed(X), projected injectively onto the fine torus (assume each period >2R+2). Include ALL its internal positive links and internal fine elementary faces. This is a full rectangular cube, not just an endpoint set. Its radius contains the four coarse corner root patches: `Patch.radius=(J+3)L`, while the four roots differ from embed(X) by at most L in each coordinate. All frame reads `Patch.usesMin/axial/via/score` (and every route between points in a patch) stay in those patch boxes, and the straight L-link connector reads between corresponding points of the two endpoint patches in `StepData.connector` stay in their rectangular union hull. The minimizing frame is fixed by the center condition, so local data with unique minimum determine it; the argument below only uses a neighborhood of locally flat fields, never asserts global continuity or uniqueness on a fallback boundary. `Patch.bondCost` uses the finite connector values. Thus K_F includes all actual reads needed for the four predictions whenever the local U is near flat; all tag indices there are from the same finite actual site/bond alphabets, and no large-volume tag summation enters the following compactness argument.

If all internal elementary fine plaquettes in K_F equal I, then its fine links are a pure gauge on the cube: construct a transport from one fixed corner along any monotone coordinate path, commute elementary adjacent coordinate steps using the flat squares, and compare the extra step against the canonical path to the adjacent site. Thus choose g_x with U_{xy}=g_x g_y^−1 for internal links. The source `travel` along any internal path is g_source g_target^-1, and the exact normalized frame at coarse root o is h(x)=g_o g_{o+x}^-1. Every expression tested by `usesMin` is I before applying chord, hence `usesMin` is strictly true (frame_cut>0), and this frame has score zero. Uniqueness at this flat local input is elementary: nonnegative average over all patch points and route orders vanishes only if each via is I, including with first point the center; the center anchor fixes h. Therefore the actual selected frame equals this h. Connector on bond oo' is the same element g_o g_o'^−1 at every patch point, regardless of tag. Its positive-weighted cost has unique minimum at that constant (weights nonnegative summing to one). Hence `usesBest` strictly true (predictor_cut>0), and the actual prediction on that bond is g_o g_o'^−1, for every tag. The predicted coarse face is exactly I. This argument uses the original patch minimizers and shared one frame tag per coarse site; it does not replace actual prediction by a separate bare average.

We claim uniform c₀>0 such that for every actual F, every compact global U,V and tag t, whenever `chord(faceValue V F)≥τ₀`,

    h_F(U,V,t)=∑_{fine f internal to K_F} price(U_f)
                 +p∑_{four positive coarse b underlying F} price(V_b P_b(U,t)^−1)
                ≥ c₀.                                                  (2)

Take the infimum over finite local link coordinates in K_F and the four positive coarse links satisfying the closed compact τ₀ constraint, with the local tag indices finite. Include all six orientations and take the smallest of their positive constants. To prove positivity, suppose a sequence has h_F→0. Compactness of the finite SU2 product gives convergent subsequences of the fine links and four coarse links (and the finite local tags if necessary). All terms in h_F are nonnegative, so all limiting fine plaquettes are I. At this limit the flat construction just proved holds. Each expression tested by `Patch.usesMin` is continuous in the local links by finite path products, and only finitely many such tests occur; hence all four endpoint root patches eventually use the actual minimizing branch, irrespective of the other chart/tag data. For the selected frames, compactness of the finite frame product supplies convergent subsequences; `Patch.score_cont` and the common closed center anchor show any subsequential limit minimizes the limiting flat score (compare with the fixed limiting flat frame). Uniqueness at that limit then forces convergence of the *entire* sequence to the flat frames. This proof handles the classical `selected` choice without a global branch-regularity assumption. Consequently each connector converges uniformly on its finite patch points to the flat bond constant. The minimizing `best` values likewise converge to that unique constant by compactness, `bondCost_cont` and comparison with the constant; the minimum costs tend to zero, hence `usesBest` eventually holds. Thus all four predicted bond values converge to the flat predictions. The noise prices tending to zero imply limiting four target links equal these predicted links, contradicting their closed chord≥τ₀ constraint. This proves (2) even if the infimum away from flatness is not attained or global predictor continuity fails. The constant depends on L,J,p, τ₀ and the fixed cutoffs/shape only, not on β,m,N, or distant fields. One can use the same compactness contradiction for varying global periods because all relevant local readings have the same injective-lift local coordinates and source formula.

## 3. Arbitrary counts and dense event

Let D(V)={coarse oriented faces F: chord(V_F)≥τ₀}, k(V)=|D(V)|. A fixed fine face can occur internally in K_F only if its base lies in that radius-R cube; there are at most (2R+1)^4 possible fine embed roots, and six orientations per coarse root. Each positive coarse bond occurs in at most six coarse oriented faces (two per other direction). Thus the uniform conservative overlap constant

    M_*=max(6(2R+1)^4,6)

suffices. By summing (2) over D(V) and using nonnegative terms,

    H(U,V,t) ≥ c k(V),       c=c₀/M_*>0.                            (3)

No restriction on configuration of deep faces, tag probabilities or relative density is used; this does not assert additivity over conditionally independent blocks. Define the closed event D_δ={V:k(V)≥δN}; for δ>6 it is empty. For actual constant V1=i,V2=j,V3=V4=1, all (12) coarse faces equal −I, so k≥N and D_1 is nonempty for τ₀≤2. For fixed V, (1),(3), β≥0, and exact ∑ℓ=1 give

    0<Z(V)≤z_p^(-4N) F_max exp(−β c k(V)).                       (4)

The c k(V) lower energy bound is pointwise, not a lower bound on the fixed V conditional denominator. It in particular supplies a suppression estimate of its globally normalized marginal after a legitimate global partition lower bound.

## 4. Lower comparison with the exact scalar reference and the exact total coarse partition

Fix any δ∈(0,6] and let ε>0 be sufficiently small as follows. If all fine links have chord from I<ε, each fine plaquette price tends uniformly to zero as ε→0 by finite products. Each fixed local predictor tends uniformly to I for all local tags, all period lifts and coarse bonds by the same flat-neighborhood argument in §2 (or by contradiction on the finite product). If in addition all coarse links are within ε of I, every noise price tends uniformly to zero. Since there are 6L⁴N fine faces and 4N coarse bonds, choose ε (depending only on the fixed parameters and δ) so that on these product neighborhoods

    H(U,V,t) ≤ c δ N/2                                              (5)

for all tags, including V=I. Use probability Haar of the open identity chord ball, b_ε>0, independent of volume. Then

    Z(I)≥z_p^(-4N) F_min b_ε^(4N_f) exp(−β cδN/2),
    ∫ Z(V)dHaar(V)≥z_p^(-4N) F_min b_ε^(4N_f+4N) exp(−β cδN/2). (6)

This lower bound is on the exact global scalar partition, with no imaginary signed source weights. It is intentionally not derived by using the point V=I as a positive-measure event. Equivalently the original normalized noise gives the exact scalar identity ∫ Z(V)dV=∫ Wilson.bare(β,U)A_m(U)dU; (6) uses the joint integral so the common noise normalization cancels directly.

Combining (4),(6), define C_det=6L⁴ log(10/γ), C_H=−4(L⁴+1)log b_ε. Then for all V∈D_δ,

    Z(V)/Z(I) ≤ exp{N[−β cδ/2 + C_det −4 L⁴ log b_ε]},
    P_coarse(D_δ)=(∫_{D_δ} Z(V)dV)/(∫ Z(V)dV)
                   ≤ exp{N[−β cδ/2 + C_det+C_H]}.                 (7)

The pointwise comparison is a density ratio only; the second compares true normalized probabilities. D_δ may have positive Haar measure but no such lower-measure assumption is needed for the upper bound. All constants are uniform at fixed L,J,p,τ₀,δ,cutoffs and bare mass window; not claimed uniformly over the original varying stage. For τ₀=temp(x)→0, the local gap c₀ can tend to zero: at U=I, all actual predictions are I, and choosing a single target-face link of chord τ₀ with the others identity gives h_F=p τ₀²/2 exactly, so the optimum uniform local gap cannot exceed p τ₀²/2. Thus the purely compactness proof of (7) does not cover all original threshold flags; §6 supplies the separate quantitative estimate at fixed L,J,p. If a count of deep sites rather than faces is desired, the native `Masks.touched` has at most four sites per face; δ_site N deep sites force at least δ_site N/4 deep faces, and (7),(10) apply with δ=δ_site/4.

## 5. Complete canonical source-weighted absolute suppression (bare Gaussian only)

Take the full actual W5 canonical retained χ and original η source coordinates (F=I, W=0) with arbitrary finite uniform upper radii h and ρ respectively; per-tag smaller prescribed radii are also bounded by these. Fixed physical weights are not rescaled. The actual source exponent after Gaussian integration is

    E(U)=−(L/2)χ^T C_c χ +(L/2)χ^T C_c Q M^−1 Q^T χ
           +√L η^T M^−1 Q^T χ −(1/2)η^T M^−1 C_f^−1 η.         (8)

It retains all source contacts and the physical dilation; no flat or free replacement. Let T=I−γM/100, r=1−γ²/400 as before, so ||T||≤r<1 and T propagates at most one cell in coarse max distance. Thus for cell projectors P_X,P_Y (full 12L⁴ fine components),

    ||P_X M^−1 P_Y|| ≤ (γ/100)∑_{j≥sep(X,Y)}r^j = (4/γ) r^sep(X,Y).

The spin-trivial Q maps each cell to its own retained block with norm≤1; C_f,C_c are unitary signed permutations within each cell. The same bound (and hence same entry bound) holds for each corresponding rectangular block involving Q, Q^T, C and their inverses in (8). For each coarse X, choose minimal signed integer representatives of relative Y on the periodic torus. Their sum satisfies

    ∑_Y r^sep(X,Y) ≤ ∑_{z∈Z⁴} r^||z||∞
                       ≤ ((1+r^(1/4))/(1−r^(1/4)))^4 = S_r.

For the complete finite exterior algebra coefficient ℓ¹ norm weighted by the stated physical radii, sum the absolute values of *all* matrix entries before antisymmetrization. There are 12 retained and 12L⁴ fine coordinates per cell; the local term C_c is a signed permutation. A conservative uniform per-coarse-site bound is

    ||E(U)||_{h,ρ} ≤ N C_src,
    C_src = 6L h² +(4/γ) S_r [72 L h² +144 L⁴ √L hρ +72 L⁸ρ²]. (9)

The exterior coefficient norm is submultiplicative: signs and repeated generators only reduce the triangle bound. Consequently the full canonical source exponential obeys ||exp E(U)||≤exp(N C_src) including all source degrees in this fixed-volume algebra. This is an extensive absolute majorant, not a connected activity bound. If physical gauge/root projection is required, integrate jointly in compact rotations; the deterministic block operator bounds persist under those rotations, so the same bound applies by triangle in the full projected source moment. No independent projection of marks is invoked.

Define the actual source polynomial density Z_src(V)=z_p^(-4N)∫ A_m(U) ∑_tℓ(U,t)e^(−βH) exp E(U) dU. Its scalar body is exactly Z(V). From (9) and positivity of the same scalar weights,

    ∫_{D_δ} ||Z_src(V)||_{h,ρ} dV
      ≤ z_p^(-4N) F_max exp{N[−β cδ+C_src]},
    (∫_{D_δ} ||Z_src(V)||_{h,ρ} dV)/(∫ Z(V)dV)
      ≤ exp{N[−β cδ/2+C_det+C_H+C_src]}.                          (10)

This controls the integrated absolute **unnormalized** physical dense sector even with the complete fixed bare source polynomial and after division by the full scalar global normalization. It does not control Z_src(V)/Z(V), a pointwise conditional logarithm, its connected supports or arbitrary finite ordered gauge derivatives. The exponential per-volume source prefactor in (10) is overcome at fixed physical radii by sufficiently large β; a running radius or interaction requires a new actual majorant. The real fixed rough V source coefficient/connected normalization tasks of #143 stay separate. The corresponding rare output cannot be removed or treated as a signed compulsory weight with a large denominator lower bound.

## 6. Explicit quadratic gap and the original moving-threshold consequence at fixed geometry

### 6.1 Local quantitative tree estimate with the actual chord

We now upgrade the local infimum c₀ to an explicit positive lower bound, without an assumed smooth minimizing-frame map. In the same injectively lifted fine K_F (radius R), set E_f equal to the sum of fine internal face prices and ε_f=√(2E_f). Every internal face chord is at most ε_f, since chord²=2 price. In SU(2) the normalized HS chord of `MatrixGroup.lean` is both bi-invariant distance and Euclidean unit-quaternion distance; the latter follows by the defining 2×2 matrix. For products, d(ab,a'b')≤d(a,a')+d(b,b'), by triangle and invariance, and inverses have the same distance.

Let `v_x` be the ordered positive-coordinate transport from the lower corner of K_F to x along axes 1,2,3,4 in fixed order. For each internal positive link x→x+e_i, compare path `v_x` followed by that link with the canonical path to x+e_i. Commute the additional i-step leftward through the positive steps of coordinate j>i, one adjacent square exchange per step. The number is at most 3·2R=6R, and each swap uses a plaquette fully inside K_F. All intermediate paths remain monotone in the cube, and arbitrary multiplying transports on either side preserve chord. Therefore

    d(v_x U_xy v_y^-1,I) ≤ 6R ε_f = a.                              (11)

Equivalently, the original links differ in chord by at most a from the exact pure gauge comparator U°_xy=v_x^-1 v_y. No global gauge alignment or output transformation is assumed; this comparator is needed only in the common lifted box. Every finite path within it of length d differs from its comparator transport by at most d a, by the same product telescoping (inverse links included).

### 6.2 The actual frame and predictor branch prices

At a coarse endpoint root o, define its comparator frame h°(x)=v_o^-1 v_{o+x}. Every root-patch route between two patch points has length at most 8R (four coordinate differences each ≤2R); center-to-point length at most 4R. For an actual axial-center frame in `Patch.usesMin`, its pointwise error from h° is at most 4R a. The evaluated `via` error (actual axial frame, actual connecting route, inverse actual axial frame) is at most (4R+8R+4R)a=16R a, since the pure gauge via is I. Consequently if

    a ≤ frame_cut/(32R),

all `usesMin` tests obey the STRICT frame_cut inequality, irrespective of tags. The actual `selected` minimizes the exact `Patch.score` with its normalized center. The comparator h°, a legal candidate, yields every via chord≤8R a and score≤(8R a)²/2. Let K_f=(card Points)²·card Lattice.Order, the fixed finite number of summands in the nested uniform average (positive, depends only on patch). Nonnegative prices imply that for the actual minimizing h, every particular via price≤K_f times its score≤K_f(8R a)²/2. Choose via from center to x with one fixed coordinate order: its chord is precisely the distance between actual transport and h(x), as h(center)=I. Triangle with the pure gauge transport comparator gives

    d(h(x),h°(x)) ≤ F a,       F=8R√K_f+4R.                        (12)

This does not use differentiability or an estimate of the Hessian of the actual minimizer. `StepData.connector` uses the two actual endpoint frames and a straight L-link path. Each connector Y_x therefore differs from its constant pure gauge comparator u°=v_o^-1 v_{o'} by at most

    C a,                       C=2F+L.                             (13)

Use actual `Patch.bondCost`, whose nonnegative weights sum to one. Its minimum cost is at most (Ca)²/2 by candidate u°. If a≤√predictor_cut/C this is strictly below predictor_cut, so actual `usesBest` holds and the predictor equals the actual selected best. There exists a point with positive weight where price(Y_x best^-1)≤the weighted mean (otherwise the mean would be strictly larger than itself). The chord between best and that Y_x is at most Ca. Adding the bound (13) proves for the actual predicted bond P

    d(P,u°) ≤ 2Ca.                                                 (14)

For the whole local argument define

    a_* = min(frame_cut/(32R), √predictor_cut/C)>0,
    K = 48RC + 2/√p,
    A_0 = a_*²/(72R²),
    c₀(τ)= min(A_0, τ²/(2K²)).                                     (15)

If a>a_*, then by a=6R√(2E_f), the fine local energy already exceeds A_0. If a≤a_*, the four actual predictions have chord distance to the four pure gauge comparator links ≤2Ca; the comparator face is I. Thus for a coarse target face of chord≥τ,

    τ ≤ 8Ca + ∑_{four b} chord(V_b P_b^-1)
      ≤ 48RC √(2E_f) + 2√(2E_noise/p)
      ≤ K√(2h_F),

where E_noise is the p-weighted sum of its four actual noise prices, and h_F=E_f+E_noise. The second inequality uses Cauchy for four terms and chord²=2 price. Hence h_F≥τ²/(2K²). The two cases prove the explicit (2) with c₀=c₀(τ), all compact fields/tags and 0<τ≤2, including the non-strict boundary. This proof pays the full patch point count and uses the literal positive branch cutoffs only; no near-best fallback regularity is required. For τ sufficiently small, τ²/(2K²)≤A_0, and c₀(τ) is exactly that second expression. More conservatively one could always use the minimum, not assert a uniform τ-independent coefficient across arbitrary parameter changes.

### 6.3 All-link lower neighborhood and Haar probability

For the global scalar lower bound take **all** fine and coarse links within the identity chord ball of radius ε≤min(1,a_*). The frame/predictor comparison above applies directly with pure identity comparator and per-link discrepancy a=ε, without the extra 6R factor. Every fine plaquette chord is ≤4ε (price≤8ε²); every actual coarse prediction chord from I is ≤2Cε, hence its mismatch with V is ≤(2C+1)ε. Summing actual terms gives

    H(U,V,t) ≤ N A ε²,       A=48L⁴+2p(2C+1)².                     (16)

This holds for all tags, including at V=I. Let c(τ)=c₀(τ)/M_* as in §3 and choose

    ε(τ,δ)=min(1,a_*, √[c(τ)δ/(2A)]).                              (17)

Then (5) holds with the precise threshold-dependent ε, and the exact denominators in (6) use this same product Haar mass. As τ→0 at fixed geometry, eventually ε=κ τ where κ=√[δ/(4 A M_* K²)]>0, because both constants 1 and a_* are fixed positive, and the small-τ term of c₀ applies.

Haar probability lower bound is explicit in this SU2 group: identify SU2 with unit quaternions S³, where left multiplication is orthogonal, so normalized surface measure is the probability Haar. For |v|<ε/2 in ℝ³, use the upper hemisphere quaternion (√(1−|v|²),v). Its chord squared from I is 2(1−√(1−|v|²))≤2|v|²<ε². The hemisphere surface element is (1−|v|²)^(-1/2)dv ≥dv. Divide the three-ball volume (4π/3)(ε/2)^3 by total S³ area 2π² to obtain

    b_ε≥ε³/(12π),     0<ε≤1.                                      (18)

Hence use C_H(ε)=4(L⁴+1)[log(12π)+3 log(1/ε)] as an explicit upper bound for the logarithmic cost in (7),(10). The pointwise comparison to Z(I) can use 4L⁴ in place of 4(L⁴+1); the global coarse scalar/source comparison must retain all fine and coarse Haar factors.

### 6.4 Actual moving flag threshold, fixed L,J,p and actual beta lower band

The original `YM/Pressure/Seeds.lean` defines temp(x)=x^(-1/2) exp[(log log x)²], betaF(G,x,L)=x+G.slopeConstant log L. The native coarse flag threshold is τ=temp(x), whereas `Coat.t` in fine charts is fiery G x L=temp(betaF); these are not identified. Use x→+∞ with fixed L,J,p, cutoffs, δ>0, bounded fixed physical source radii h,ρ, and beta≥u·betaF(G,x,L) for a fixed u>0 (the original `Buy.quoted` lower-band hypothesis; in particular beta≥u x/2 eventually). Then τ>0, τ→0, and

    beta τ² ≥ (u/2) exp[2(log log x)²].

This dominates log x: setting y=log log x, the ratio of exp(2y²) to log x=exp(y) tends to infinity. By (17),(18), for all sufficiently large x the exact denominator costs satisfy C_H(ε(τ,δ))=O(log x), since ε=κτ. The fixed geometric C_det, C_src are finite (γ and L fixed). Thus eventually

    C_det+C_H(ε)+C_src ≤ beta τ² δ/(8 M_* K²).

Equations (7),(10) give the following actual same-marginal comparison for event D_δ at τ=temp(x), at this fixed geometry:

    P_coarse(D_δ) ≤ exp[−N beta τ² δ/(8 M_* K²)],
    (∫_{D_δ} ||Z_src(V)|| dV)/(∫ Z(V)dV)
                 ≤ exp[−N beta τ² δ/(8 M_* K²)].                 (19)

Strict native `flags(temp x,V)` flags at least one incident site of a face only if its chord>τ; each such face touches at most four sites. Therefore if at least δ_site N actual coarse sites are flagged, D_δ occurs for δ=δ_site/4, and (19) applies. This is genuine suppression of an extensive density of the **actual moving-threshold** coarse flags in the globally normalized bare measure, including absolute complete canonical source polynomial mass before conditional normalization. It does not suppress every (e.g. single or sparse) rough output or supply the actual fixed rough-V connected logarithm. Constants may depend extremely badly on L,J,p and cutoffs; the original changing calendar must check their dependence rather than invoke the fixed-geometry asymptotic across stages. Neither generated interactions, untruncated charged/noncanonical sources nor continuum theory are inferred. No use of this global rarity can lower-bound the fixed rough-V conditional denominator relative to its corresponding numerator.

## 7. Scope versus G33/G35

G33 warns that an already established uniform small-field integration operator with explicit radius losses is not the interacting induction. G35's actual documented counterexample concerns candidate interactions (not a Wilson physical output). Equations (2)–(10) are actual bare physical compact suppression at genuinely deep *output* roughness. They neither replace G35's warning with a physical failure nor establish the missing global control on generated interactions. The precise obstruction to existing weak/sparse transfer families in `dense_rough_scope.md` is likewise not a statistical nonmixing theorem. The local compactness gap here says exactly that an extensive deep output requires an extensive joint energy expenditure, not how the conditional statistical system behaves after that expenditure has been normalized away.

## 8. Finite verification and independent scope

`DenseRoughMarginal.lean` (Lean 4.36.0, Mathlib v4.36.0) verifies thirteen abstract finite-incidence, quadratic-gap and exponential-comparison theorems: sum_local_energy_le, dense_global_energy, extensive_boltzmann, normalized_exp_comparison, dense_marginal_comparison, dense_scalar_probability, dense_exponential_rate, four_mismatch_square, threshold_square, quadratic_threshold_gap, lower_neighborhood_energy, moving_threshold_rate, monitor_log_ratio. Executed `lake env lean ../../cliff40-09/DenseRoughMarginal.lean` from the independent audit project, exit 0; every declaration uses only propext, Classical.choice, Quot.sound, no sorryAx. The actual compactness/uniform branch-continuity and quantitative lex-tree/branch geometry, Haar and source-norm binding are written source-pinned analytic proofs, not an entire October Lean port.

Executed `python3 -I -B verify_dense_rough_marginal.py`, exit 0: 54 local box/read inclusion controls, 36 four-dimensional overlap counts, 3848 coarse bond incidences, 96 exact double counts, 96 exact multiplicative exponent comparisons, 12 periodic geometric sums, 4 actual coordinate count controls and 6 exact moving-threshold checks plus 96 actual rational SU(2) lex-tree tests, 96 quantitative local-gap/denominator tests, 96 moving-threshold reserve tests and 24 exact Haar-chart scalar tests. Four exact negatives (small torus wraps; overlapping local energies cannot be charged once; small unnormalized numerator does not imply a small conditional quotient; unpaid source/denominator cost can cancel the entire suppression). These are finite verification controls, not a proof of actual thermodynamic mixing or the compactness lemma.

Separate independent AI scope review by /root/astra_measure verified the actual Patch min/branch continuity at flat configurations (not assumed globally), full box reads and overlap constant, actual Wilson+noise normalization and genuine Haar neighborhoods, Pf singular-value comparison, coefficient exponent signs/counts, periodic geometric sum, and the fixed rough-V/global distinction. PASS at stated bare global marginal scope; no physical conditionally normalized mixing or C15 closure. It is possible τ₀=2 defines a null event under Haar; the pointwise deep density bound still applies (and a positive-measure neighborhood exists for any τ₀<2 around the displayed dense example).

Independent fresh_scope_audit independently verified the fixed threshold proof and the new explicit quantitative §6: actual lex-tree path exchanges, exact orientation, frame min and predictor strict branch cutoff tests, full local score counts, Haar identity-ball lower, actual source C_src and moving original coarse temp(x) versus fine fiery, actual Buy lower beta band, all geometry/threshold quantifiers and no fixed-V mixing claim. PASS; root final Lean 13 declarations and exact Python replay passed. Same-family AI review, not external human refereeing. No new G guardrail is proposed or C15 score requested.
