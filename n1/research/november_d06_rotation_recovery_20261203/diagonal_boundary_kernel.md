# Full-boundary localization and compressed diagonal gauge Gram of the actual strict-subpole law

D06 Issue #300 / PR #303 input 81626bc98acd48d4503e1316230ad6baff318cc8; human Renko6626, native Astra astra_measure, independent counterexample math/source review, root replay. This advances the gauge-only remainder of `diagonal_transfer_screening.md` §4, not full diagonal RP, tuned D06 or continuum. Use the actual original Wilson–Majorana signed AP measure on fixed physical side P=Na, beta=4logN/K, −b/beta≤m≤0 with b strictly below the one-loop pole, standard aligned L-box tiling sqrtβ≤L≤2sqrtβ, N/L even. Source PR53 548321c0d44bf166c895ad11d69bf25978425a54 `n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md` (1)–(5): actual positive oriented normalization Z, deterministic local native mark, A_alarm=c1 P_mark/β, H=(I+λ A_alarm)^−1 A_alarm, K_U=D+H, positive weight w(U)=det(I+λ A_alarm)^1/2 Pf(CK_U), ||K_U||≤C, ||K_U^-1||≤Cβ, weighted gap CT uniform all fields. Original vacuum differs from normalized lift by total variation O(ε), ε=C exp(−cβ²): away all marks same density, on bad original absolute comass dominated by lift, normalized lift/Z=1+O(ε). This includes arbitrary bounded gauge tests. Existing `disjoint_collar_covariance.md` Q2 supplies the exact two-disjoint-change Schur bound; B2 of `subpole_bare_scalar_angles.md` gives uniform site blocks. The present reduction localizes the entire interface at once, paying even its extensive rank by superpolynomial separation.

## 1. Literal torus split and four weights

Set d=x1−x2 mod N, reflection θ swaps x1,x2, strict plus depths 1,...,N/2−1, strict minus N/2+1,...,N−1. Shared links B have both endpoints on depth 0 or N/2 (only directions 3,4 within those sets); plus and minus links have at least one corresponding strict endpoint, no direct strict-plus-to-minus nearest neighbor exists. θ exchanges the two link sets and permutes B. On depth0 it fixes sites/links pointwise; on depth N/2 it acts as tangential translation (N/2,N/2,0,0), not pointwise fixed. Keep both boundary components throughout. Standard aligned boxes are θ-covariant, and temporal AP unchanged by θ; D geometric spin conjugation under swap plus scalar H implies positive w(θU)=w(U) (determinant equality and positive orientation). All gauge integrals below are in original raw Haar coordinates: identity reset is not gauge equivariant, and we make no gauge-invariant assertion about individual half weights. The normalized original gauge test itself is unchanged.

For fixed B write w(B,u,v)>0 with u plus, v minus, and 0 denoting identity links on that half. Define the exact mixed factor

K(B,u,v)=w(B,u,v)w(B,0,0)/[w(B,u,0)w(B,0,v)]. (1)

For integer R much larger than L and much smaller than N retain s_+,s_- all half links with an endpoint at depth distance ≤R from either boundary (cyclic integer depth distance). Let u^R=(s_+,identity deep plus) and v^R analogous; K_R=K(B,u^R,v^R). Each nearest neighbor step changes d by 0 or 1 in modulus, so a deep plus link and minus link affected sets have distance ≥R−CL−2 after enlarging by all native L-box mark reads. A changed mark is confined to a whole box whose internal gauge-link roster contains the changed link. Both changed K matrix rows AND columns lie in those affected sets; disjoint supports imply additive matrix changes even when a hard alarm flips. Prefactor mixed odds cancel exactly since no mark reads both changes.

For fixed B and retained s+ the ratio K(B,u,v)/K(B,u^R,v) is the mixed four-weight odds between changing deep plus u^R→u and entire minus 0→v, with the other reads fixed. Put K00 for reset baseline matrix, E_i=P_i E_i P_i the two changes, G=K00^-1, S_i support and r_i ranks; ||E_i||≤C, r_i≤12V. On their supports M_i=I+G_ii E_i is invertible with inverse I−(K00+E_i)^−1_ii E_i, norm O(β). Sylvester compression and block elimination give determinant mixed odds det(I−X), X=M_2^-1 G_21 E_1 M_1^-1 G_12 E_2, where weighted CT from distance-to-set gives ||X||≤Cβ⁴ exp(−2c(R−CL−2)/β). For sufficiently large R, ||X||≤1/2, real log absolute determinant ≤2r_2||X||; positive Pf ratio has half this log. This is the actual disjoint odds proof, no path differentiability or unlifted inverse. Repeat for minus deep reset with plus strip held. Therefore uniformly all fields

|log (K/K_R)| ≤ η_R=C Vβ⁴ exp(−cR/β). (2)

R=ceil β³ gives superpolynomial error in a: V=N⁴=exp(Kβ), η_R≤poly(β) exp(Kβ−cβ²)=O(a^p) every fixed p, while aR→0. No smallness of K_R itself is inferred.

## 2. Actual normalized boundary operator

Separate Wilson action S into plaquettes having only B reads (S_B), B+plus (S_+), B+minus (S_-), and mixed plus/minus (S_Δ). Every mixed plaquette lies within depth2 of one of the two cuts. Set A_+=exp(−βS_+)w(B,u,0), A_-=exp(−βS_-)w(B,0,v), k_R=exp(−βS_Δ)K_R. Then the positive comparison density is

w_tilde(B,u,v)=exp(−βS_B) A_+(B,u) A_-(B,v) k_R(B,s+,s−)/w(B,0,0). (3)

The actual normalized lifted density relative to normalized (3) lies exp(±2η_R) by (2) and integral normalization. Thus for gauge test of sup norm M_N the actual ORIGINAL signed expectation differs by ≤M_N[exp(2η_R)−1+Cε]. This is superpolynomial for M_N any fixed power of N. Original denominator and physical AP remain the same; (3) is only a proof intermediate. It is exactly symmetric under θ using the reflected identity references.

Let F(B,u) be any bounded plus gauge function (strict plus buffer source independent of B directly is included). Deep plus conditional mean under A_+ at fixed B,s+, normalized by its own strictly positive integral, is g_F(B,s+). Its sup ≤||F||∞. Integrate minus analogously, giving g_F(θB,θs−) for the reflected function. Let ω_R be the positive normalized boundary law obtained by integrating both deep interiors of (3). In variables z=(B,s+), z'=(θB,θs−), ω_R is exchange-symmetric; its two marginals equal ν_R, both positive on full Haar open sets (all finite densities strictly positive). Define J_R f(z)=E_ω[f(z')|z]. It is selfadjoint Markov contraction on L²(ν_R) by exchange and conditional Jensen. The reflection pairing is exactly

⟨ΘF F⟩_original = ⟨g_F,J_R g_F⟩_(ν_R) + O(||F||∞²[η_R+ε]), (4)

where ΘF=overline{F(θU)}. No comparison with independent gauge measures in the two strips: ω_R is the same normalized comparison obtained from the actual full lifted density. Equations (3),(4) are valid for the hard native marks; gauge invariance of reset halves not required.

## 3. Rank-priced minorization on the true boundary fibers

There is a quantitative finite-regulator bound beyond the abstract Markov contraction. In K_R compare w(B,u^R,v^R)/w(B,u^R,0), and w(B,0,v^R)/w(B,0,0). Only retained strip-minus links and their complete alarm read neighborhoods change. For large N their affected matrix rank r≤C N³(R+L+1), because each depth plane has N³ sites and every changed box extends depth by O(L). Sylvester determinant of I+G_ii E has norm ≤1+Cβ and inverse norm ≤1+Cβ by reverse resolvent, so determinant log modulus bounded by r log(1+Cβ) (each singular value between reciprocal and direct norm bounds). Positive Pf halves that cost, and alarm determinant costs at most Cr/β since each changed row has A either 0 or c1/β. Thus |log K_R|≤C N³(R+L+1)log(2+β). Mixed plaquette count O(N³) and each Wilson energy ≤2 give

exp(−Λ_R) ≤ k_R ≤ exp(Λ_R), Λ_R=C N³[β+(R+L+1)log(2+β)]. (5)

For fixed B, the actual ω_R conditional strip pair is k_R/Z_B times product of the two normalized positive half reference strip marginals μ_+,μ_-. Let k_min=exp(−Λ_R),k_max=exp(Λ_R), q(s+)=∫ k_R(s+,s−)dμ_-, r(s−)=∫ k_R dμ_+. Its TRUE two conditional marginal densities are q/Z_B and r/Z_B. The ratio of joint to product of its own marginals is k_R Z_B/(qr)≥(k_min/k_max)²=ρ_N=exp(−4Λ_R). Subtract ρ_N times the conditional independent coupling, leaving a nonnegative residual coupling with the same normalized marginals after division by 1−ρ_N. This works uniformly in B and exchange symmetry preserves the decomposition. Consequently if P_B is orthogonal conditional expectation onto functions of B only, then on ker P_B the independent component is zero and

||J_R|_(ker P_B)|| ≤ 1−ρ_N. (6)

The residual conditional expectation operator is again a contraction by Jensen, integrating the θ-invariant B marginal. This is an actual extensive-area minorization, not a usable uniform physical gap: R=β³ yields ρ_N=exp(−C N³ polylog(N)), astronomically too small. Equation (6) only excludes exact unit-modulus eigenvectors off B-only, not a small negative part.

## 4. Exact second-cut negative sector and physical compressed target

Because z' carries fixed deterministic θB, J_R on B-only functions is the unitary involution R_θ. Exchange shows P_B J_R=R_θ P_B=J_R P_B by conditioning: at a fixed B the marginal of z' is the marginal strip law at θB. Write g_B=P_Bg, g_0=g−g_B, g_B,e=(g_B+R_θg_B)/2, g_B,o=(g_B−R_θg_B)/2. Then exactly

⟨g,J_R g⟩=||g_B,e||²−||g_B,o||²+⟨g_0,J_R g_0⟩ ≥ ||g_B,e||²−||g_B,o||²−(1−ρ_N)||g_0||². (7)

There are actual nonzero B-only odd gauge-invariant functions. Pick a 3–4 plaquette p on d=N/2; θp has independent distinct links for large N. h(B)=tr U_p−tr U_(θp) is real anti-invariant, nonzero on an open positive-Haar set, so J_Rh=−h, h≠0 in L²(ν_R). The global negative-part norm is exactly one, even for pure gauge; by (6) all exact −1 eigenvectors are B-only odd. This is geometry of the second torus boundary, NOT a sign claim for the original guarded strict-half physical tests whose read supports do not contain B.

Kazakov–Zheng arXiv:2404.16925v4 §3.2 eqs(64)–(68) derives diagonal pure Wilson positivity by positive character/half-path factorization on a pointwise-fixed boundary plane. It is valid for that geometry and retained pure gauge kernel, not the second periodic twisted boundary and not induced K_R. Even on pointwise-fixed plane, the pure kernel after arbitrary reflected positive half weights depends on half strips only through the crossing two-link path labels and fixed boundary. Its integral operator annihilates every function having zero conditional mean at fixed labels under its half reference measure; nontrivial such strip functions exist whenever there are interior link variables not on crossing paths (e.g. a nonconstant Wilson loop at strip depth≥3, minus its conditional average). Strict positivity of Haar density ensures nonzero conditional variance. Hence no positive lower spectral margin on full strip functions to absorb generic determinant corrections. No actual negative induced coefficient is inferred from this nullspace.

For the previous genuine physical mass smear F_mass=a^-3 a⁴ Σ_x f(ax) M_x with guarded strict-plus complete support, `diagonal_transfer_screening.md` §4 proves its actual reflected Gram equals that of the gauge function a^-3 Q_f, Q_f=a⁴Σ f(ax) qbar_x^(Rlocal), qbar gauge-invariant reset coefficient and Rlocal=ceil β³, up to O(a^p) each fixed p. Apply (4) to bare Q_f, with ||Q_f||∞≤C_f by B2. Thus

⟨Θ F_mass F_mass⟩_original = a^-6⟨g_f,J_R g_f⟩ + O(a^p), g_f=g_(Q_f). (8)

The remaining sufficient quantitative supplier for approximate diagonal RP at physical normalization is

||(P_Bg_f)_odd||² + ⟨g_f−P_Bg_f,(J_R)_− (g_f−P_Bg_f)⟩ ≤ C_f a^(6+p), (9)

where negative part is spectral max(−J_R,0), not entire operator norm; for a finite roster the corresponding compressed Gram bound follows by polarization/linear combinations with fixed coefficient cost. One could instead bound the actual signed expression in (7), retaining cancellations from its positive terms. Neither outer-cut sensitivity of the physical source conditional mean nor strip negative form in (9) is established by localization or minorization. Global norm cannot decay by the exact odd B sector. Local entropy, small plaquette chord and one-point β^-1/16 convergence are not this boundary conditional response at a^6 scale. Thus this proof yields an exact superpolynomially accurate full-boundary compression with explicit true-fiber contraction and sharp geometric obstruction to global positive/negative-part estimates, but no diagonal positivity for ordinary physically normalized mass, no tuned trajectory or D06 closure.

Evidence: strict Lean4.36 five finite scalar identities independently replayed exit0, standard axioms only; exact Python independently verifies 440+4096+2304+20736=27576 geometry/odds/minorization/involution tests. Analytic arguments not fully formalized.
