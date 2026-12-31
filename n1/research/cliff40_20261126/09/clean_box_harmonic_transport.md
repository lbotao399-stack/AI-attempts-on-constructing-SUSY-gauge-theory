# Actual clean-box harmonic conditional transport for fixed V, and true averaged covariance across one fluctuating block

Independent Astra work #143/PR #208. Original October archive @3456e5e75cf8d4cd558955a5c7638fba2d68f464 `YM/RG/{Patch,Block}.lean` and Branch/Transport,Predict,Covariant. W5 bare @a901387556ac578738baa8c5e0c5360bcc865656 (7),(10)–(13),(20); original actual Q/D_W, mass |m|≤γ, thermal signs retained. Uses exact cell-root quotient `gauge_fixed_rough_boundary.md` §1, quantitative actual local comparator `dense_rough_marginal.md` §6, local reconstruction and annealed witness law `replica_switch_rough_path_draft.md` §2 and `fine_curvature_chessboard.md` §§4–5. Fixed L,J,p and branch cutoffs/receipt; appropriate admissible periods and local lifts. No altered regulator, kernel, tag law or physical radii.

**Claim.** On the actual rooted quotient, the true conditional density restricted to a small PRODUCT logarithm box has a volume-uniform positive Hessian, if the coarse target and held exterior in its complete interaction collar are locally clean. This is proved from the actual frame minimizer and predictor, not assumed Gaussian charts. It yields exponential covariance/transport inside this truncated conditional through a harmonic weighted Neumann energy estimate. Comparing to the unrestricted actual conditional and averaging over the true common-V replica law pays bad exterior and truncation exits using original annealed witness probabilities, producing a true weighted covariance bound across one finite clean block. The error grows with block volume; full multiscale fluctuating-collar traversal/disconnected Hit is not proved.

## 1. Actual analytic minimizing branch near a flat local patch

Let P be the finite actual patch with N_P=card Points, center o. Use local SU2 logarithm coordinates in a small fixed neighborhood of I, all group expressions real analytic there. At identity fine links the actual anchored score is
    score_I(h)= average_(x,y,l) price(h_x h_y^-1),
with h_o=I. Every term nonnegative, and the center-to-x term forces h_x=I if the score zero. Thus the unique global minimizer is I. In frame-log coordinates b_x (b_o=0), its quadratic Hessian is
    D² score_I(0)[b,b]=N_P^-2 Σ_(x,y)|b_x-b_y|²
      = (2/N_P)Σ_x |b_x|²−(2/N_P²)|Σ_x b_x|²
      ≥(2/N_P²)Σ_x |b_x|²,
because only N_P−1 summands can be nonzero. This uses literal nested uniform average `Patch.score`; route labels all have identical value at identity. For actual link variables near I, the score is analytic in all finite link and frame log variables. The finite-dimensional analytic IFT applied to the gradient in b gives a unique analytic stationary minimizer in a small neighborhood. Any sequence of actual global minimizers whose links approach I must converge to I: score at the identity-frame trial tends to zero, compact frame space gives limit points, each has zero flat score and center anchor. Thus for sufficiently small link neighborhood EVERY actual global minimizer lies in the IFT uniqueness neighborhood, equals this analytic branch, and no hidden global competing minimizer. All actual `usesMin` strict tests use finitely many axial frame routes, each continuous with chord zero at identity, so they hold in a sufficiently small neighborhood and frame choice is independent of tag.

For a connector Y on the same neighborhood, `bondCost` in unit quaternion coordinates is exactly 1−<Σ_x weight(x)Y_x,u>, the weights nonnegative summing to one. Near the constant identity connector its weighted mean has norm>1/2; the unique best is its normalized weighted mean, analytic, and its cost tends to zero. The literal positive `predictor_cut` guarantees actual `usesBest` there. Thus on a fixed small clean local patch neighborhood the original actual predictor P_b is analytic in links, independent of all selected tags/seeds, and the same-label frame/predictor masses are uniform on their original alphabets. This derives the analytic branch specifically from actual source definitions. Under a compact pure gauge comparator, apply the original covariance and root rotations to reduce the patch to identity; derivative norms in Lie coordinates are unchanged by the adjoint rotations. Fix smaller compact coordinate neighborhoods inside these IFT branches. All finite local derivatives of orders needed below are bounded, defining fixed constants via their suprema (no uniformity in changing L,J/cutoffs).

## 2. Flat local tangent reconstruction and coercive Hessian (no global gauge assumption)

Let A be an arbitrary finite subset of whole coarse primitive cells (each cell block contains all anchored residual fine links, site/bond seeds and, if used, rooted-H rotations). Interior and exterior conditioning is by these entire primitive cell blocks, not only selected links. Use exact rooted cell forest variables Z, tree links I, and deterministic coarse lift Z#(V) (intra-cell I, crossing positive coarse bond V_b). Write actual residual coordinates
    Z_e=exp(a_e) Z#_e(V),  a_e∈R³,
with exp of the unit-quaternion imaginary tangent. Tree variables are absent. Let H=S_W+p Σ_b price(V_bP_b^-1), the original dimensionless scalar joint energy (noise constants canceled only for conditional laws). At V=I and a=0, all fine face values and noise mismatches I. For tangent v on residual log coordinates, let C_P(v) denote derivative of the actual fine plaquette log (ordinary oriented curl at flat), and B_b(v) derivative of the actual mismatch log (sign immaterial). Thus
    D² H(0)[v,v]=Σ_P |C_P(v)|²+p Σ_b |B_b(v)|².         (1)

There is a LOCAL coercivity inequality per residual edge, not merely a global gap on periodic flat fields. Apply the exact local reconstruction proof of replica_switch §2 with its local fine total E_e=Σ_(P inside K_e) price(U_P), retaining √(2E_e) in the lex bound rather than replacing by a worst threshold. At V=I, Z=exp(t v), this gives
    chord(Z_e,I) ≤ C_0√(2E_e)+1_(cross e) chord(P_b,I)
for all sufficiently small t (uniformly all tags by §1 branch), with C_0=[4(L−1)+1+2C]6R_f on the fixed actual witness box. Divide by |t|, use chord(exp tv,I)/|t|→|v|, and differentiate the actual analytic maps. Squaring proves
    |v_e|² ≤ 2C_0² Σ_(P in K_e)|C_P(v)|²+2·1_cross|B_b(v)|².  (2)
This needs only data in the fixed complete K_e (including both root paths and predictor reads if crossing); gives a finite local matrix inequality for arbitrary tangent vectors on this box, with tree tangents zero. On arbitrary finite A, sum (2) over edges anchored there, v zero elsewhere. Each fine plaquette counted at most M_0 times in these fixed-size boxes (finite geometry), each positive coarse b has exactly L³ positive fine links crossing its boundary, so
    Σ_e |v_e|² ≤ C_gap (Σ_P |C_P(v)|²+pΣ_b|B_b(v)|²),
    C_gap=max(2C_0² M_0,2L³/p).
All relevant witnesses are within a fixed coarse enlargement of A. This flat gap holds with any fixed p>0, independent volume/boundary. The tree gauge only removes the original H; the noise controls its remaining root motion.

We now prove positive Hessian near curved locally-clean V WITHOUT a globally near-identity coarse gauge. Choose a fixed padding radius R_pad large enough to contain every witness box for e anchored in A, every complete local scalar potential whose reads meet A, and their full coarse reference alignments. Assume every coarse plaquette in this padded region has chord≤s_c (small), with all required local lifts injective. For each individual e reconstruct a local pure gauge comparator of V on its complete lifted coarse box using lex path square swaps as in dense_rough_marginal §6. Each local coarse link then differs from that pure gauge by ≤C_lex s_c for fixed radius (each elementary swap ≤s_c). A corresponding cell-constant gauge on this box sets the comparator to identity, so the actual reference Z# cross links become within C_lex s_c of I, internal/tree links are I. The log coordinates transform orthogonally at their starting roots, since exp(a_e)Z#→exp(Ad g_start a_e)(g_start Z# g_end^-1). There is no need for different boxes' local gauges to coincide.

Assume every active residual coordinate and held exterior coordinate in this fixed read collar is in |a_e|≤s_a. In each local aligned witness box, the current compact links and target links are near identity by O(s_a+C_lex s_c), hence §1 analytic branch applies. Write F_P(a)=log U_face, F_b(a)=log(V_bP_b^-1), using local logarithm in the aligned gauge (the group values are near identity, so norms and derivatives transform by fixed orthogonal rotations). Each has finite local derivative maps continuous in reference links and a, and bounded second derivatives on smaller compact neighborhoods as §1. By finite-dimensional mean-value bound, after the local gauge the norm of the difference of its Jacobian from the flat Jacobian C_P or B_b is at most K ε, where ε=s_a+C_lex' s_c, multiplying the ℓ² norm of tangent on its full read variables. Choose fixed enlarged C_lex' and K uniform over the finite local rooted shapes; all derivatives are of the actual analytic maps, not derivatives of indicator functions. This comparison can be made separately for each e's proof of (2), with the SAME aligned gauge for its finite box; norms of tangent/read differences and resulting actual derivative norms are independent of gauge.

Using |flat applied v|²≤2|actual D F_w v|²+2K² ε²Σ_{read w}|v|² in (2) gives, for each e,
    |v_e|² ≤ C_2 (Σ_(P in K_e)|DF_P v|² +1_cross p|DF_b v|²)
                    +C_3 ε² Σ_(j in K_e+)|v_j|²,
for fixed C_2,C_3 (pay p^-1 if needed). The finite read enlargement K_e+ includes every derivative variable. Summing e in A with v zero outside, every tangent counted in at most M_1 fixed boxes and each derivative witness bounded overlap, hence
    ||v||² ≤ C_4 (Σ_P|DF_P v|²+pΣ_b|DF_b v|²)+C_5 ε²||v||².
Choose fixed s_a,s_c such that C_5 ε²≤1/2. This establishes the actual local derivative gap
    Σ_P|DF_P v|²+pΣ_b|DF_b v|² ≥ κ_d ||v||², κ_d=(2C_4)^−1. (3)
All terms here hold at the current actual U extending arbitrary far exterior, because v zero outside and complete scalar reads contained in the pad.

For each local price, as a function of its face or mismatch log F, price=1−cos|F|, so on a sufficiently small fixed log neighborhood its Hessian in F is ≥½ I and gradient norm≤|F|. The actual |F|≤K' ε and D²F bounded locally by K'' ||v_read||² by §1. Chain rule therefore gives
    D² price(F(a))[v,v] ≥ ½ |DF v|²−K'K'' ε ||v_read||².
Sum all original Wilson and p-weighted noise terms whose reads meet A; bounded overlap of finitely many fixed-radius scalar reads gives error≤C_6 ε ||v||². Terms outside A constant. Shrink the SAME fixed s_a,s_c so C_6 ε≤κ_d/4. From (3),
    D² H_A^y(a)[v,v] ≥ κ_0 ||v||², κ_0=κ_d/4>0.        (4)
This is actual uniform coercivity of the original clean conditional local energy, even when V is arbitrary far outside its pad and held links there arbitrary. No global gauge alignment, no assumption p small, no use of global rarity as conditional mixing. Constants can be terrible but finite fixed geometry.

## 3. Positive Hessian of the actual truncated conditional, with full Pf weight

Use a product cube Ω_A={|a_e^j|≤a_0, j=1,2,3 for all active residual links}, a_0 small so √3 a_0≤s_a above, inside injective exponential coordinates. Condition on all external residual links and original seeds y. Require external residuals in the complete scalar read collar to lie in the same product log cube and coarse V small on the pad as in §2. The true conditional law RESTRICTED to Ω_A is an actual positive normalized measure. Every scalar noise term whose full possible reads meet A is on the actual analytic min/best branch uniformly throughout this cube and collar; hence independent of interior/exterior seed choices relevant to A. Terms not meeting A cancel. Thus the interior seeds are independent uniforms and can be integrated exactly. The same is true of independent h rotations (source payoffs should be averaged jointly as needed).

Relative to Lebesgue coordinate base on Ω_A, its exact density is proportional to exp(−𝓥(a)), with
    𝓥(a)=β H_A^y(a)−log f_m(Z(a,y))−Σ_(e in A) log J_Haar(a_e),
J_Haar(a)=(sin|a|/|a|)² up to constant. This is the original Haar exponential-chart Jacobian (smooth positive in chosen cube), not a Gaussian replacement. Its block Hessian bounded by fixed constant. Pf log Hessian bounded in ℓ² operator norm uniformly volume as follows. For link log derivative coordinate i, ∂i M has support K_i of at most 12(L⁴+2) components, norm bounded C_L by compact adjoint Wilson/Q path derivatives. ∂i∂j M=0 for distinct links except within a common Q cell (Wilson depends on single link); near pairs' local derivative norm/rank bounded. These statements follow literally from Q shortest paths and affine Wilson hops, also for left group tangent differentiation at arbitrary compact far exterior links. The real positive Pf log derivative is
    ∂i∂j log f=(1/2)Re tr(M^-1 ∂i∂j M − M^-1 ∂j M M^-1 ∂i M).
Near pairs bounded by γ^-1 and local rank/norm. For separated supports K_i,K_j, second derivative of M zero and insert support projections; actual W5 Neumann gives ||P_{K_i} M^-1 P_{K_j}||≤cγ r^(d−2)_+, where d is coarse anchor distance and cγ=γ/[100(1−r)]. Consequently with fixed C_pf,
    |∂i∂j log f| ≤ C_pf r^(2(d−2)_+).                    (5)
This is uniform ALL compact configurations, including arbitrary far exterior and actual thermal sign. Finite density of derivative indices per cell (≤12L⁴) and geometric shells give bounded row sum and weighted row sums with e^{κ d} for κ<−2log r. Symmetry gives ℓ² Hessian norm ≤fixed P0. Add Haar block Hessian bound. Thus for β sufficiently large and actual good collar,
    Hess 𝓥 ≥ (β κ_0−P0)I ≥ βκ_0/2 I.                  (6)
There is also a uniform weighted absolute Hessian row bound sup_i Σ_j e^{κ d(i,j)}|Hess𝓥_ij|≤C β for fixed sufficiently small κ: scalar part finite-range with bounded analytic derivatives, Pf from (5), Haar diagonal cell. Moreover the weighted-conjugation error reserve sup_i Σ_j (e^{κ d(i,j)}−1)|Hess𝓥_ij|≤βκ_0/4 after choosing κ small enough (fixed geometry, β≥1), by finite range and summable Pf dominated convergence. These are explicit finite rate selection inequalities, not the stronger original chart/Cash admission. All hold for any admissibly large A and period.

## 4. Weighted Neumann harmonic covariance proof, including hard rectangular boundary

Let P_A be this exact normalized smooth strongly log-concave probability on the rectangle Ω_A. Write H=Hess𝓥 and L_N=−Δ+∇𝓥·∇ with reflecting Neumann boundary, symmetric nonnegative in P_A. For smooth real F solve L_N u=F−E F with mean-zero u and ∂normal u=0. Existence in H¹ follows by Lax-Milgram on mean-zero functions: for finite rectangle, strictly positive bounded smooth density has Poincare inequality from ordinary cube inequality (its constant need not be volume-uniform for existence). The gradient energy identity below gives uniform bound.

For rigor at the hard cube faces, reflect u and the density evenly across every coordinate face to a larger periodic rectangle. The weak Neumann equation gives the extended divergence equation −div(ρ∇u)=ρ(F−EF); ρ is positive Lipschitz on this finite torus (bounded derivatives on each original reflected cube), F even continuous Lipschitz. Difference quotient test with −D_{−h}D_h u gives H² regularity: the main term controls ||∇D_h u||² by lower bound on ρ, and derivative-of-ρ error bounded by Lip(ρ)||∇u||·||∇D_h u||, RHS bounded by the finite L² difference quotient dual estimate, so uniform in h. Thus each u_i=∂i u has H¹ trace and vanishes at its own two reflecting faces by odd reflection. To avoid any multiplication of a distributional Hessian by a boundary trace, argue directly in the reflected divergence equation. Let h=F−EF and V_i denote the piecewise smooth derivative ∂i𝓥 on reflected cubes. Differentiating −div(ρ∇u)=ρh weakly, with ∂iρ=−ρV_i, gives for any v∈H¹
    ∫ρ ∇u_i·∇v = ∫ρ (∂iF−V_i h) v + ∫ρ V_i∇u·∇v.
Take v=w_i²u_i. The reflected V_i is piecewise Lipschitz with jumps ONLY across i-normal reflection faces (other normals are tangential for ∂i); the trace of u_i vanishes on those faces, so V_i v is H¹ on the full reflected torus, with weak derivative equal to its piecewise product derivative. The original weak equation is valid with this test and says
    ∫ρ V_i∇u·∇v + ∫ρ Σ_j V_ij u_j v = ∫ρ h V_i v.
Subtract using this exact identity to obtain
    ∫ρ ∇u_i·∇v + ∫ρ Σ_j V_ij u_j v = ∫ρ (∂iF) v.
Reflection parities make every integrand even in the reflected coordinate faces, so its integral over the torus is the common reflected-copy factor times the integral on the original cube. No interface or corner boundary term survives. This establishes the weighted Neumann identity below directly with weak H¹ tests and the trace-zero factor, not by free Euclidean integration by parts across hard guards.

Let indices i refer to the three log components of each active link with anchor distance d. For positive constant weights w_i with w_i/w_j≤e^{κ d(i,j)} and its reverse, test the differentiated equation by w_i² ∂i u and sum:
    E Σ_i w_i² |∇∂i u|² + E Σ_ij w_i² (∂i u) H_ij (∂j u)
           = E Σ_i w_i² ∂i u ∂i F.
The first term nonnegative. Write g_i=w_i∂i u. Weighted Hessian is ordinary g^T H g plus error matrix entries H_ij(w_i/w_j−1), whose row and column absolute sums ≤βκ_0/4 by §3. Schur norm bound and (6) leave ≥βκ_0/4 E||g||². Cauchy gives
    ||w∇u||_(L²(P_A)) ≤ 4/(βκ_0) ||w∇F||_(L²(P_A)).
By original weak Poisson identity Cov(F,G)=E∇u·∇G. Choose w_i=exp(κ dist(anchor i,S_F)), where F reads complete support S_F⊂A. Then w∇F=∇F, and
    |Cov_P_A(F,G)| ≤ [4/(βκ_0)] ||∇F||₂ ||e^(−κ dist(·,S_F))∇G||₂.       (7)
In particular if G also supported S_G⊂A, this is ≤[4/(βκ_0)] exp(−κ dist(S_F,S_G))||∇F||₂||∇G||₂. Smooth bounded complex/coefficient payoffs follow by real/imag components and norm triangle. This treats strong quadratic interactions by actual coercivity, not by their swap-activation probabilities. The product cube truncation and good held collar remain essential hypotheses.

## 5. Actual truncated conditional boundary transport across a clean box

Take the same fixed V and A, and any two external configurations y,y' whose residual links in its complete scalar read collar are in the same small log cube. Seeds arbitrary, far exterior links arbitrary. Interpolate each held collar log coordinate along straight line, staying clean throughout. For far exterior links outside all scalar read supports intersecting A, interpolate by any compact left group path of uniformly bounded length (SU2 diameter π), with arbitrary far field during motion. All original local Wilson/noise factors meeting A remain analytic; changes to external seeds have no effect there. Thus differentiating the true normalized truncated expectation is legitimate throughout (compact chart and smoothly varying potential, actual constants canceled):
    d/dt E_{A,box}^{y(t)} F = −Cov(F,∂t 𝓥)
for a local interior F independent of held exterior (complete read support⊂A).

For one exterior coordinate i of such path, G=∂_i𝓥 has interior gradient ∂jG=∂j∂i𝓥. Its mixed derivative column obeys
    Σ_(j∈A) e^{κ d(i,j)} |∂j∂i𝓥| ≤ C_b β
for uniform C_b: clean scalar local derivatives finite range on collar, far outside no crossing scalar terms; Pf mixed derivative (5) holds also for arbitrary compact exterior left tangent, and Haar no crossing. Thus triangle metric
    ||e^(−κ dist(·,S_F))∇G||₂
       ≤ Σ_j e^(−κ dist(j,S_F)) |∂j∂i𝓥|
       ≤ C_b β e^(−κ dist(i,S_F)).
Apply (7) and integrate each exterior link path with bounded length, sequentially (all collar values remain in cube). Sum over exterior indices; at most fixed # per coarse cell. If D=dist(S_F,A^c), then for κ'>0 smaller than κ, shell counting
    Σ_(i outside A) e^(−κ dist(i,S_F)) ≤ C |S_F| e^(−κ' D),
by summing around each support site on actual periodic max-distance lattice. Thus
    |E_{A,box}^y F−E_{A,box}^{y'} F|
       ≤ C_T |S_F| ||∇F||_∞ e^(−κ' D).                (8)
Here gradient is Euclidean over all actual interior log variables and uniform over the clean chart, so full finite-payoff derivatives paid. This is a volume-uniform harmonic good-box boundary traversal in Lipschitz observable metric, not arbitrary bounded-function TV or full coupling. Far held exterior may be arbitrarily rough; no assumption they are globally all-good. If canonical payoffs depend on H variables they are first jointly averaged within the tested local payoff, since independent h and all original scalar factors H-invariant.

## 6. Restore actual unrestricted normalization and average over true replica law

Let F,G bounded payoffs with disjoint complete coarse supports, S_F⊂A and S_G⊂A^c, where A is the whole coarse primitive-cell subset just specified, so G is measurable with respect to held exterior including its required original seed and independent H-rotation reads. F smooth on the above clean chart, with bound a_F on all compact fields (fixed original canonical word/score weights), G need only bounded a_G. For original actual ν_V, let f_A(y)=E[F|outside=y]. Conditional expectation of F in restricted Ω_A differs from f_A by at most 2a_F ν_V(Ω_A^c|y); this is exact comparison of probability and its conditional-on-event, not a redefinition of true denominator. Under the true common-V two replica law ℛ_2=μν_Vν_V, average these two exit probabilities by tower:
    E_μ E_{ν_V} ν_V(Ω_A^c|outside)=P_joint(Ω_A^c).
By local reconstruction (2) of replica_switch, for moving witness s small enough so C_w s implies the actual residual log lies in our fixed cube, this ≤C |A^pad| π, using true annealed original fine/noise witness probability. The bad exterior-collar event of either replica is paid by the same joint union bound. Coarse V bad in its fixed padded scalar read alignment region is paid by native coarse flag marginal from fine_curvature_chessboard (8), since the moving flag smallness eventually implies fixed s_c and any large coarse plaquette gives some flagged site. Let π_β combine these actual one-replica witness/flag bases, tending to zero at least exp(−cβ temp²) at fixed geometry and actual late band.

On the remaining good coarse/collar event use truncated transport (8). On failures use 2a_F. Therefore the original same-V conditional expectation obeys the genuine average transport on two actual exteriors:
    E_ℛ2 |f_A(Xout)−f_A(Yout)|
      ≤ C_T |S_F| ||∇F||_∞ e^(−κ'D) + C_R a_F |A^pad| π_β.       (9)
Actual H averaging of F local and complete reads handled as in §5; source norm version via sum of coefficientwise gradients. We did NOT bound arbitrary fixed-V posterior exit probability, which could be large; it is averaged by true tower identity only.

The original exact covariance identity conditioned on A^c gives Cov_νV(F,G)=Cov_νV(f_A(outside),G). Two replicas and |G(X)−G(Y)|≤2a_G then give
    E_μ |Cov_νV(F,G)|
      ≤ C_T a_G |S_F| ||∇F||_∞ e^(−κ'D)
            + C_R a_F a_G |A^pad| π_β.                 (10)
This is a true scalar-marginal-weighted conditional covariance for disconnected complete supports, including propagation through a fluctuating block (not just a fixed collar). For bounded complete local F and A taken a radius-D neighborhood of its support, |A^pad| bounded by |S_F| times O((D+R_pad+1)^4). The first term decays in D, but second grows polynomially times rare π_β. Choose D≤dist(S_F,S_G)−1 and e.g. of order log(1/π_β) to obtain a small plateau at late coupling. It is NOT summable over arbitrarily large separations at any fixed β; an actual multiscale resampling/graded transport through many sparse bad components is still required. No product of these averaged transports along a path is claimed: doing so would require simultaneous good-path conditional coupling and bad witness receipts under that exploration, not merely marginal union bounds. This is a concrete clean-box supplier for that future step.

No pointwise arbitrary rough-V mixing, all-degree norm, generated interaction Hessian admission, or C15/#143 closure. Constants depend on fixed L,J,p, actual positive branch receipt and bare mass gap; no uniformity across changing calendar without fresh quote.

## 7. Finite formal/symbolic checks

`CleanBoxHarmonic.lean` eight declarations anchored_cauchy, frame_gap, absorb_derivative_gap, hessian_reserve, schur_point, neumann_gradient, boundary_weight, restore_transport compile exit 0 in Lean 4.36.0/Mathlib v4.36.0 with only propext, Classical.choice, Quot.sound. They verify the actual finite anchored frame Hessian inequality (after vector components summed), local derivative absorption, scalar chain-rule reserve, Schur pointwise quadratic bound, weighted Neumann energy algebra, boundary metric and restoration cost. Actual analytic IFT/branch identification, local gauge comparison and operator Hessian, finite rectangular Neumann PDE proof and probabilistic restoration are source-pinned written analysis, not fully formalized physical theorem.

`python3 -I -B verify_clean_box_harmonic.py` exact finite PASS: 300 anchored vector-frame Hessian controls, 500 perturbation and price-reserve inequalities, 63 rational finite harmonic inverse/Schur matrix proxy controls, 100 finite actual-denominator conditional restoration tower checks. Matrix proxies are algebra checks only, not numerical simulations of actual October conditional or PDE. Independent review requested before publication.

## Independent AI reviews
Astra_referee checked literal Patch minimizer, anchored Hessian, complete actual predictor branch, patch gauge alignment, compact Pf Hessian and state-specific exterior transport. Proof_audit independently checked reflected weak Neumann equation, hard cube traces, both weighted Schur directions, boundary interpolation and true conditional exit tower. The weak product-test cancellation and whole coarse primitive-cell convention were incorporated. Eight Lean declarations compile, exact Python 300/500/63/100 controls pass; formal scope finite Hessian and transport payment algebra, not a formalized PDE or entire original measure. The additive rare-exit plateau is not summable at arbitrary distance.
