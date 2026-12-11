# R150: original smooth Wilson–Majorana microscopic cut has a constant fermion surface price and a quenched Rényi-2 boundary source envelope

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, human Renko6626; native Dot author lane r150_scalar. Input `45bedd70cae7bcf1782a6b2f0f08d7637fca46dd`; acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Same actual R134 gap-matched smooth positive fundamental representative μ_c, homogeneous strict subpole real masses, even all-AP, β=4 log N, a=P/N on fixed P or P~sqrt N calendars. No Codex, grade, route, G or owner edit. This is an actual source-space conditional pressure estimate; it does not supply the remaining H3 signed angular shell bound.

**Advance:** the R88 rank cut's determinant free-energy cost can be sharpened from O(A log β) to **O(A)** by the actual gap-matched scalar compression and a nearest-hop attenuation interpolation. A genuine microscopic cut has conditional interior/exterior Rényi-2 divergence at most CA once the gauge separator is held; including the separator gives **Rényi-2 area law** O(A log β), not just average ordinary information. Conditional exterior densities have an exponential-probability bound on their whole likelihood-ratio L² norm. Consequently an all-profile conditional source-pressure/score bound holds simultaneously on one high-probability set of actual exterior histories, with the *selected* small-response B_m coefficient on delocalized signed directions. The exceptional exterior sector of the actual physically normalized angular covariance is paid at any fixed power from this exponential tail. This is distinct from any claim of a small typical predictor or a global conditional MGF without a surface intercept.

Pinned sources: R88 `actual_point_to_set_entropy.md` 1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4 §§1–4; R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §§2–4 (literal same P polynomial and actual normalization); `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 §§1–3 (rooted resolvent, all-field q and Hessian, true source pressure); R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1 §4; R149 `next149.md` 00387ed2dbe5fd2a07759c3ef2d610feb522d0b6. Use actual finite trace range R=O(β²logβ), actual pure Wilson gauge plaquettes and original signed bounded-pair restoration exactly as those pins. The auxiliary cut below is used only for comparison of the positive density; no physical transfer of a cut fermion gap or homogeneous pressure to a cut law.

## 1. Actual attenuation, not a fieldwise gapped cut

For any set of base sites B, let X be all stored fundamental links whose stored base lies in B and Y the rest. Let crossing bonds be those with one endpoint in B and one outside (include the periodic seam). Their number n_cross is at most CA, with A the R88 count of microscopic boundary sites; for a side-b cube A<=Cb³. In the spin-color matrix define D_0=P_B D P_B+P_{B^c} D P_{B^c} and D_t=(1−t)D_0+t D for t∈[0,1]. This leaves the complete diagonal Wilson/mass terms in place and multiplies each crossing off-diagonal hopping coefficient by t, including its paired reverse hop and its genuine AP sign. For every real profile v with ||v||∞<=κ/β in the same admitted cube, D_0(v) is a block compression of D(v), so ||D_0(v)||<=||D(v)||. Convexity bounds ||D_t(v)|| by the same original B_D and hence the R134 fixed polynomial P was valid on its spectrum without changing B_D or clipping radius. Set H_t=γ5 D_t=H_t*, F_t=Tr P(H_t)/4 (the same polynomial of R134). γ5 commutes with the site cuts; all Hermiticity identities are unchanged.

Use actual D_t=K_t+W_t+M_v with K_t*=-K_t. For each stored positive hop e=(x,y), let T_e be its unitary signed AP adjoint color transport (identity on spin), and w_e=t if crossing, else 1. The precise quadratic form of the attenuated Wilson part is

    <ψ,W_t ψ> = (1/2) Σ_e [ w_e ||ψ_x−T_e ψ_y||²
                           +(1−w_e)(||ψ_x||²+||ψ_y||²) ] >=0. (1)

Indeed dropping the edge terms without the diagonal penalty would give a different matrix; keep the original 4I from the eight incidences at every site. The free positive nearest-hop adjacency A_free has weights 1/2. Since W_t=4I−A_t with A_t the unitary weighted adjacency, expanding exp(s A_t) and taking pathwise operator norms gives

    ||E_x* exp(−s W_t) E_x|| <= exp(−4s) (exp(s A_free))_(x,x).

The scalar free heat walk is the same unattenuated periodic one as R134; signs and unitary products each have norm one, weights <=1. No assertion of Loewner comparison of W_t with |H_t|. Therefore A_t^+=W_t+β^-1 I satisfies exactly the rooted bounds used by R134, ||(A_t^+)^-1/2 E_x||<=C and Tr E_x*(A_t^+)^-2 E_x<=C(1+log β), uniformly in t, all fields and admitted v. Finite periodic zero-mode price β²/N⁴ is swallowed on the stipulated calendar.

For clarity reproduce the required R134 shift on this actual attenuated matrix. The original Hermitian part M_v>=−c0/β remains unchanged, E_x fibers unchanged. With u=c*/β the same cutoff, G_0=(D_t+i u γ5)^-1=(H_t+i u)^-1 γ5 and ||G_0||<=u^-1. Set δ=(c0+1)/β, G_+=(D_t+i u γ5+δ I)^-1. Its conjugation by (A_t^+)^-1/2 has real part >=I, so ||(A_t^+)^1/2 G_+ (A_t^+)^1/2||<=1. The twice-iterated resolvent identity is G_0=G_++δG_+²+δ²G_+G_0G_+, giving uniform sandwiched bound C as δβ and δ²β/u are O(1). γ5 commutes with A_t^+. For P_s=1_[−s,s](H_t), Re<D_t ψ,ψ> on its range is <=s||ψ||², hence ||(A_t^+)^1/2 P_s||²<=s+C/β. The actual R134 f=L'/2 equals Re(s+i u)^-1 plus g with |g(s)|<=C u²/(|s|+u)³. Its dyadic weighted form estimate consequently holds verbatim for H_t: on [2^j u,2^{j+1}u] the correction sandwich costs O(2^-2j), including the lowest band. With the rooted heat bound and R134 uniform polynomial C¹ approximation f_R=P'/2≈f, this proves

    ||E_x* f_R(H_t(v)) E_y||<=C                         (2)

for every x,y, no gap of H_t and no cut-law signed denominator. This is the actual new interpolated version of the all-field R134 §1 estimate.

By trace-polynomial cyclic differentiation,

    ∂_t F_t=(1/2) Tr f_R(H_t) ∂_t H_t.

Each crossing bond contributes just its two finite-rank nearest-hop blocks to ∂_t H_t. Their spin-color norm is O(1) and rank bounded by 24; (2) pays the trace of each term by O(1). Summing all crossing bonds and integrating t proves the **constant per boundary bond** price

    |F_1(v,U)−F_0(v,U)| <= C n_cross <= CA                  (3)

uniformly in all fields and admitted arbitrary real mass profiles. This improves R88 O(A logβ) even though both complete matrix factors may have zero eigenvalues. This does not use an inverse on the cut event or a derivative of the actual native lift.

Moreover if v is supported at sites at distance >R+2 from all crossing bonds, then

    F_1(v,U)−F_0(v,U) = F_1(0,U)−F_0(0,U)                  (4)

**exactly**. Expand the same trace polynomial as finite closed words in the nearest-hop/diagonal H entries. A monomial contributing to the difference must have a crossing hop; to change under v it must also visit the perturbed site. Its length <= degree(P)=O(R), impossible for the stated separation (choose R enlarged to the complete polynomial word radius). There is no approximation in (4), no repeated choice of the compression based on profile, and all AP signs remain. This means the determinant seam change is a strictly source-profile-independent boundary interaction for deep interior source tests, not that their conditional expectations agree under the two laws.

### 1a. Direct cut mass-score difference has squared surface norm, not collar-volume norm

The same actual attenuated operator also retains R134's sharper **mixed** mass/hopping Hessian. Let Lβ=1+log β; in a simultaneous mass direction h and real attenuation direction s the tangent is the genuine selfadjoint

    J=γ5 diag(h)+s ∂_t H_t,

and H''=0 for this affine matrix path. The bound is evaluated at each t∈[0,1] and admitted base v (one-sided derivatives at endpoints suffice). By fixed-degree nearest-hop row Cauchy–Schwarz,

    J² <= C diag_x(|h_x|²+s² deg_cross(x))⊗I.

Here deg_cross counts incident crossing bonds; Σ_x deg_cross(x)=2n_cross. There is no interaction range R in this operator stencil. Use the actual rational-plus-correction DD decomposition from R134 clip_entropy134 §2: the rational part has its sandwiched two-resolvent trace bound via the shifted identity above; for the correction write w(λ)=1/(|λ|+u), z(λ)=u²/(|λ|+u)³ and use |g^[1](λ,λ')|<=C(z(λ)w(λ')+w(λ)z(λ')). With the same low spectral estimate for H_t, the A_t^+-sandwich of z is O(1) and of w is O(Lβ), by dyadic summation. Symmetric eigenbasis AM–GM gives ||(A_t^+)^-1/2 J (A_t^+)^-1/2||_HS² <= Tr[(A_t^+)^-2 J²], and the latter is <=C Lβ(||h||₂²+s² n_cross) by the rooted heat diagonal proved above. The compression C² error is dimension-free here at this local tangent price, since it is <=sp||J||_HS² in the divided difference. Thus the **actual** interpolated Hessian satisfies

    |D²F_t[(h,s),(h,s)]| <= C Lβ² (||h||₂²+s² n_cross).

If n_cross=0 nothing changes. Otherwise polarize with directions (h,±||h||₂/√n_cross), divide their diagonal difference by 4 times this latter scalar. This proves

    |∂_h ∂_t F_t| <= C Lβ² √n_cross ||h||₂.

Let q_t,x=∂_(v_x)F_t(v,U) for every site (not a new lift, no normalized conditional expectation). Integrate t at a fixed field and base real profile and dualize over deterministic h of unit Euclidean norm to conclude

    ||q_1(v,U)−q_0(v,U)||₂² <= C Lβ⁴ A.                    (4a)

This improves the crude collar-volume price O(AR) from O(1) rooted marks and exact read support. The difference vanishes exactly off the same microscopic interaction collar of width R from (4). In particular for arbitrary real v in the admitted cube, integrating the mass profile segment gives

    |(F_1−F_0)(v,U)−(F_1−F_0)(0,U)|
       <= C Lβ² √A ||v restricted to the R collar||₂.

The same proof works for any many-cell partition, all crossing bonds attenuated together; A is their total microscopic boundary count, since row degree remains bounded. This is an actual deterministic bound on the direct *determinant interface* mass-score difference at the same field, not the difference of pressure derivatives across separately normalized gauge laws. Gauge-mediated conditional correlations still require (12) and are not bounded by (4a).

## 2. Full actual boundary likelihood-ratio square law

On the same Haar product use ρ proportional to exp(−β E_W+F_0(0)), retaining EVERY ordinary Wilson plaquette including crossing ones. Let Z denote those links in X which are used by some gauge plaquette also reading Y, and X'=X\Z; |Z|<=CA by unit stencil. Under ρ, X',Y are independent conditionally on Z, because the cut fermion trace separates X,Y exactly, and every mixed gauge plaquette reads only Z,Y. All conditional densities positive smooth, with Haar reference on compact products. Fix d=CA as in (3). From literal weight tilt exp(F_1−F_0) and conditional normalizers on each Z=z,Y=y,

    e^(-2d) <= dμ_(X'|z,y)/dρ_(X'|z) <= e^(2d).

Averaging over μ(Y|Z=z) gives same bounds for dμ_(X'|z)/dρ_(X'|z); hence

    dμ_(X'|z,y)/dμ_(X'|z) <= e^(4d).                     (5)

Also the reciprocal bound holds. This is a deterministic, actual conditional interior ratio on every held boundary/strip and yields D_2(μ_(X',Y|z)|| μ_(X'|z)⊗μ_(Y|z))<=4d uniformly in z (integrate the pointwise ratio under its joint law). In particular the **fermion-only coupling across the fixed gauge separator costs O(A)** even in Rényi-2; R88 ordinary conditional mutual information had O(A logβ).

Let π_Z(z)=dμ_Z/dHaar_Z. At any held full exterior, a single-link log-density has log-Lipschitz K<=Cβ by the actual R134 rooted single-link full trace bound plus Wilson fixed incidence. Its normalized Haar density is therefore <=C(1+β)^3: a ball of geodesic radius 1/(1+Cβ) about the maximum has density >=e^-1 times maximum and Haar mass >=c(1+β)^-3. For coarser conditioning the upper bound is preserved by averaging the full-conditional densities. Chain the |Z| links one at a time given Y=y. It follows that

    dμ_(Z|Y=y)/dHaar_Z <= L_Z=[C(1+β)^3]^|Z|.

For actual X=(X',Z), set r_y(x)=dμ_(X|Y=y)/dμ_X(x). Combining the two exact conditional density ratios,

    r_y(x',z) <= e^(4d)L_Z / π_Z(z) = exp(S)/π_Z(z),
    S=4d+log L_Z <= C A log(2+β).                          (6)

The π_Z factor may be tiny; we do not replace it by a uniform lower bound nor discard rare gauge histories at this step. Its reciprocal cancels EXACTLY under the actual joint marginal: E_μ[1/π_Z(Z)]=1. Averaging the square of r under the product equals averaging one power under the joint, so

    E_Y R_y <= exp(S),   R_y=∫ r_y(x)^2 μ_X(dx),
    D_2(μ_(X,Y)||μ_X⊗μ_Y)=log E_Y R_y <= S.               (7)

Indeed apply (6) to E_joint r_Y(X). This is full actual Rényi-2 divergence with microscopic area, not a claim of closeness: e^S may be enormous. At any fixed y, ordinary conditional entropy D_y=E_(X|y) log r_y <= log E_(X|y) r_y=log R_y by Jensen. Markov gives the **one quenched good set** (independent of source profile)

    μ_Y(log R_y>S+u) <= exp(−u), u>=0.                    (8)

Thus all exterior conditional entropy and L² likelihood-ratio statements below hold with probability 1−exp(−u), with no finite net over the extensive source vector and no conditional mixing estimate. If A=0 the cut trivial and r_y=1.

## 3. Literal conditional pressure and all signed smooth directional source scores

Take core sources whose complete q_c,x=∂_(v_x)F_1 read lies in X (or deeper X' for (4)); f_x=q_c,x−E_μ q_c,x. The actual original R134 source cube yields for deterministic h supported there, ||h||∞<=κ/β,

    log E_μ exp(Σ h_x f_x) <= B0_m ||h||₂² + ε_N,
    B0_m= C[1+A_m+(1+logβ)²].

The R134 selected common mass has B0_m=O(β^(1/3)); the direct separate-mass average of B0_m may be O(β^(4/3)); for fixed deterministic profiles the R129/R134 averaged log-MGF has sharper β^(1/3)+log². Do not optimize a mass-adaptive profile against the latter average. By Hölder conjugate exponents p and p/(p−1), p>=2 and ||p h||∞<=κ/β, and log-convexity of moments of r_y with E_(μ_X)r_y=1,

    log E_μ[exp(Σ h f)|Y=y]
       <= p B0_m||h||₂²+ ε_N/p + (log R_y)/p.             (9)

Proof: for q=p/(p−1)∈(1,2], E r_y^q<=R_y^(q−1) by log-convex interpolation between its first and second moments. Therefore the log cost in Hölder is (q−1)log R_y/q=log R_y/p exactly. **One event (8) controls every such h and every p**, including highly delocalized profiles and signed difference of axial/diagonal real directions. This is not a conditional centered quadratic MGF without an intercept. In particular the score directional bound follows either by entropy duality D_y<=log R_y or by optimizing (9). Define Δ_x(y)=E[f_x|Y=y]. For every deterministic profile v and τ satisfying 0<τ<=κ/(β||v||∞),

    |Σ v_x Δ_x(y)| <= B0_m τ ||v||₂²+(S+u+ε_N)/τ        (10)

on (8)'s good set (both signs of h=τv; no random-profile averaging needed). Since the bound holds for all profiles on that same event, one may optimize there:
if τ*=sqrt((S+u+ε_N)/(B0_m||v||₂²)) is admissible, the bound is 2 sqrt(B0_m(S+u+ε_N)) ||v||₂. For smooth normalized real profiles on a side-b cube with ||v||∞/||v||₂<=Cb^-2, A<=Cb³, u=O(logN), and b any fixed positive power of N below N/8, τ*||v||∞<=C sqrt((b³logβ+logN)/B0_m) b^-2=o(β^-1), using B0_m>=1. Hence **the small B0_m selected branch applies to all such signed directions**, even though the componentwise nonlinear constrained optimizer can saturate on some coordinates. This is a quenched directional statement, not an improved bound on the unconditional covariance operator (the latter already has a smaller spectral norm bound).

Write the true conditional pressure difference as

    L_y(h)=log ∫_X exp[−β E_W(X,y)+F_1(h,X,y)] dHaar_X
           −log ∫_X exp[−β E_W(X,y)+F_1(0,X,y)] dHaar_X.

The literal finite-range mass profile is changed only in the core. Pure exterior terms cancel. Differentiate under the compact integral, without moving any gap event: ∂_{h_x}L_y(0)=E[q_c,x|Y=y]. R134 all-field Hessian gives uniform |F_1(h)-F_1(0)−Σh q|<=C(1+logβ)^2||h||². Thus (9), plus the same conditional log-MGF for −h (Jensen gives log MGF(h)+log MGF(−h)>=0), shows the actual **two-sided** conditional pressure bound

    |L_y(h)−Σ h_x E_μ q_c,x|
       <= (p B0_m+C(1+logβ)²)||h||₂² +(S+u+ε_N)/p      (11)

for p>=2 with p h admissible. Optimize p on small fixed directions, subject to admitted profile amplitude; this is finite positive-volume differentiability at the same source law. Subtracting two signed profiles h,h' cancels the true linear homogeneous term if they have identical lattice sum; any difference in that sum remains explicit. The conditional source response depends on the actual exterior shape via L_y, not on a changed homogeneous law. Formula (4) means the boundary determinant interaction used in the preceding cut comparison is exactly independent of those deep source profiles.

## 4. Physically paid exceptional exterior sector; exact remaining signed angular covariance

For separated balls B_0,B_h radius b>>R with complete interaction neighborhoods disjoint (d∞(0,h)>C(b+R)), condition on their common exterior Y. The actual μ_c finite-range weight factors into the two conditional interior laws. With the same R134 original scalar mean µ and q_x, the original centered covariance equals

    C_m(h)=E_Y[ (∂_{v_0} L_(B0,Y)(0)−µ)
                 (∂_{v_h} L_(Bh,Y)(0)−µ) ].             (12)

These are the true interior conditional pressure derivatives; not replacement by the cut density ρ. The use of single-ball vs common exterior gives the same conditional means here, since the exterior difference is the other independent ball. Similarly both scores may use arbitrary deterministic profiles supported in the disjoint cores. The conditional normalization has zero mixed interior profile derivative by exact factorization; the mixed marginal likelihood score identity is therefore the corresponding covariance of the two exterior scores. Contacts at closer separations are not covered by (12).

For any given polynomial-size roster of sets (all translated balls or deterministic rectangles and their disjoint unions are allowed), choose u=c_p logN in (8) with c_p sufficiently large. A union bound under the true law covers all their exterior projections so all score envelopes in §3 hold simultaneously except probability O(N^-p) for any prescribed p. In particular each factor of (12) is bounded O(1) by the actual R134 all-field scalar mark, regardless of its conditional density. Discarding the exceptional histories in products or using zero-filled predictors costs O(N^-p) per pair uniformly, also for a signed complex phase after splitting real/imaginary. For the original angular test ψ_bar(ah) of R61/R149, compact fixed support with bounded sup, the physical a^-2 per pair price summed over h is <=C a^-6 N^-p; since a^-1<=CN both calendars, choose p>6 and the exceptional part is o(1), or any desired fixed power. Transfer only this bounded centered product to the original scalar qpoly law via R134 actual superpoly signed comparison. Do not transfer Renyi density moments by TV or condition a signed measure.

No estimate here bounds (12) on typical exterior histories at physical a^-2 scale. The directional bound (10) contains a surface factor b^(3/2), rather than a physical angular cancellation. It should not be confused with an O(a²) angular spectral difference or enough for the R61 sufficient signed shell r^-2−η bound. No cancellation is implied even when h and h' are rotated smooth profiles with equal lattice sums. The next necessary genuine supplier remains a **signed anisotropic conditional pressure response / exterior law correlation** on the actual ensemble, with both the source Hessian and original normalization; the separation and rare-entropy sector here are paid. No uniform cut Poincare or physical transfer gap, tuned D06/D10 or grade change.

## Verification

Finite auxiliary exact and Lean checks cover the attenuation edge penalty algebra, positivity, microscopic boundary likelihood-ratio identities and directional optimizer. The rooted resolvent/heat domination, actual infinite families of conditional pressure and finite-volume physical estimates above are analytical derivations, not claimed fully Lean verified. Author execution receipt below, independent source/math review required for use.

**Author replay (actual native environment).** `python3 -I -B r150_scalar/verify_cut_renyi150.py` exited 0: five actual immutable Git source pins, 7060 exact rational adjoint-rotation weighted edges (including all-AP seam signs) and 15 full four-dimensional torus Wilson quadratic identities, 400 exact finite nearest-hop closed-word cut/profile independence checks, 6849 conditional density-ratio guards, 1513 Rényi/Cauchy guards, 1250 exponential-tail arithmetic guards, 180 optimizer comparisons, 48 physical price cases, and 1575 exact mixed polarization/balanced-tangent guards for (4a). The finite sparse-matrix closed words test support algebra only, not an interacting fermion determinant computation. `ROOT="$PWD"; cd lean-tools/audit; PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/r150_scalar/CutRenyi150.lean"` exited 0 after removing an unused finite-lemma variable and correcting duplicate helper insertion. All eight declarations (including two mixed polarization helpers) depend only on propext, Classical.choice and Quot.sound; no sorryAx.
