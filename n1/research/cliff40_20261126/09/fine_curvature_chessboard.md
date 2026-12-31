# Bare fine-curvature joint large deviations by all-AP comparison and Majorana reflection positivity

Issue #143 / PR #208. Actual October `YM/Lattice/{Scale,Site}.lean` @ `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, actual `n1/research/october_recovery_20261125/15_majorana_block.md@17afe8b9a789252b287ff4faab11af546ad16052` §§1.1–1.5,2,5; W5 `n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md@a901387556ac578738baa8c5e0c5360bcc865656` (7),(10)–(13),(20). Chessboard reference Fröhlich–Israel–Lieb–Simon, CMP 62 (1978) 1–34 II.B, original manuscript https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/FROHLICH/1978-1980/P_78_199/P_78_199_web.pdf; Biskup Theorem 5.8 https://arxiv.org/abs/math-ph/0610025. A direct identical-event chessboard proof is given below.

**Scope.** Actual bare W5 fine law, fixed odd L≥3, |m|≤γ=2/[L³(L²−1)], actual common coarse side n divisible by four. The physical law retains its original single thermal AP seam. For k specified distinct fine plaquettes and s∈(0,2],

    P_phys(all k chords≥s) ≤ min(1, exp(2 C_L) p_B^(k/D_g)), D_g=16·6(2L)^4,                      (1)

with constants below; at fixed L, s~const temp(x), and actual β lower band, sufficiently late x yields exp(−β s² k/(16 D_g)) uniformly k and common period. This gives annealed arbitrary-shaped native coarse flag suppression including local absolute canonical source payload. NOT fixed-V conditional RP, fixed-V connected logarithm, all-source read-support factorization or generated-interaction induction. Auxiliary spin structure is a comparison only, not a changed physical input.

## 1. Uniform spin comparison on actual isotropic torus

Let N_f=(Ln)^4, D=12N_f and M_s=D_W[s Ad U](m)+Q[s Ad U]^TQ[s Ad U] with flat sign cocycle s. A_s=L^(-6n^4) Pf(C_f M_s)/Pf(C_f)>0. Note15 gap and spin reality hold for arbitrary O(3) W, hence all flat sign cocycles. W5 norm ≤10 and Re M≥γ hold in the full signed mass window; positivity follows by continuity from large positive mass (leading coefficient Pf(C_f), no zeros by gap on the entire intermediate range), and real Pf ratio by spin B conjugation. The physical sign has thermal holonomy −1, spatial +1. Move its seam to a cell boundary by on-site ±1 conjugation; note15 Q1.b implies Q covariance and unchanged scalar body. Introduce additional AP seams on spatial **cell boundaries**, all four holonomies −1, giving auxiliary A_ap. With these placements all shortest Q paths are intra-cell, so Q and Q Gram identical for the two structures, U held fixed.

For both T_s=I−γM_s/100, ||T_s||≤r=1−γ²/400<1 by W5. Trace-log converges and Pf positivity fixes real logarithm:

    log A_s = const − ½ Re Σ_{j≥1} tr(T_s^j)/j.

Const cancels. For j<n the trace expansions agree exactly: every nonzero product is a closed sequence of site/color/spin indices; its coarse cell sequence stays or moves one axis step. The only differing coefficients are the signs on spatial inter-cell Wilson hops. Lifting the sequence to Z⁴, each net displacement is a multiple of n of magnitude≤j<n, hence zero. The flat seam sign product equals the winding parity, so every closed monomial agrees. Q Gram is wholly within cells. Thus

    |log A_ap−log A_phys| ≤ D Σ_{j≥n} r^j/j ≤ 12L⁴ n³ r^n/(1−r) ≤ C_L,
    C_L=12L⁴(3/(e(−log r)))³/(1−r).                                                    (2)

The last bound maximizes x³ exp(x log r). The common-side n^4 (actual Scale.side) is essential; no general anisotropic uniformity claimed. Both scalar laws have original Wilson factor and probability Haar, so for any nonnegative fine U payoff F,

    E_phys F ≤ exp(2 C_L) E_ap F,                                                       (3)

using actual numerator AND actual denominator pointwise comparisons. No extensive Fmax/Fmin cost in this transfer.

## 2. Gauge-invariant half algebra and exact crossing-link gauge fixation

Choose any normal axis and a reflection through a cell-boundary link-midplane and its opposite cut. Fine normal coordinate t mod N=Ln places plus sites 0,…,N/2−1, minus others; σ(t)=−1−t. Both cuts between whole cells (n even); σ maps centered cells to cells. Move the normal AP seam to t=N/2−1 by on-site ± conjugation, leaving perpendicular AP seams unchanged. Thus sign at cut t=N−1 is +1, opposite −1. Gauge-invariant half functions depend only on links with both endpoints in their half and are invariant under arbitrary gauge on its sites. All internal plaquette events qualify. Note15 Q1.b gives actual full SU2 gauge covariance of Q Gram and scalar Pf (not just rooted H).

All crossing links of two cuts have DISTINCT minus endpoints (half width≥6). Condition their values and choose gauge at each minus endpoint to set its crossing link to I (if e plus→minus choose h_minus=U_e; if minus→plus h_minus=U_e^-1), others I. For each held set, all remaining link Haar coordinates undergo fixed left/right multiplication preserving product Haar. Both half gauge-invariant tests, full Wilson action and Pf body unchanged. Integration over crossing coordinates now mass 1, leaving independent Haar within two halves, with crossing links I, precisely for this RP test. No restriction of the original measure or claim for non-invariant half functions.

## 3. Majorana reflection cone, including orientation

Actual note15 gamma Hermitian, C=σ1⊗iσ2 real skew unitary, Cγ_j C^-1=−γ_j^T, γ_j²=I. Set R=−Cγ_naxis. Then R^T=R, det R=1, R bar R=I (symmetric unitary), and

    −R^T bar C R=C,
    −R^T overline(Cγ_j)R=Cγ_j for transverse j, and −Cγ_naxis for normal j.                 (4)

These follow from (Cγ_j)^T=Cγ_j, bar C=−C^-1, bar γ_j=−Cγ_j C^-1 and Clifford anticommutation. Define anti-linear order reversing Θ: reflect links by σ with oriented inversion, Θψ_x=Rψ_{σx}, Θ(AB)=Θ(B)Θ(A). Θ²=I. This is a reflection proof involution, not a physical spin transport. For a quadratic term, order reversal introduces minus sign as in (4). Thus within-half exponent A_+=−ψ^T C M ψ/2 restricted to plus maps under Θ to minus exponent: normal hopping direction reverses, transverse unchanged, perpendicular AP signs unchanged; Q^TQ is whole-cell, real, spin scalar and maps by the exact all-shortest path bijection note15 Q1.c. A_+ and ΘA_+ are even, so commute.

Cross exponent per link with x plus, y=σx minus is ψ_x^T C P_+ ψ_y at ordinary cut (y=x−e_n) and −ψ_x^T C P_- ψ_y at AP cut (y=x+e_n), P±=(I±γ_n)/2. The factor 1/2 in quadratic is removed by combining two equal terms using skew transpose. Color is I by §2. Since (CP±)^T=−CP∓, reordering minus variables first gives exact identities

    ψ_x^T C P_+ ψ_y=(Θψ_x)^T P_- ψ_x,
    −ψ_x^T C P_- ψ_y=(Θψ_x)^T P_+ ψ_x.                                                   (5)

In fact K=−R^-1(CP)^T before AP sign. Both P± Hermitian nonnegative projectors. Write K=H*H so each term is Σ Θ(f_i) f_i, f_i=(Hψ_x)_i. The cone of finite nonnegative sums of ΘF F for parity homogeneous F is closed under products: commuting F past ΘG and reversing ΘF ΘG yield equal parity signs, which cancel. Hence the cross exponential is a finite cone expansion (Grassmann nilpotence); internal exponent e^(ΘA_+)e^(A_+) is already cone form.

Wilson crossing plaquette after crossing links fixed I reduces to u v^-1 or inverse with u transverse plus link, v reflected minus link. Its action factor apart from e^-β is exp(β Re tr(u v^-1)/2)=exp(β Σ_{a=0}³ q_a(u) Θq_a(u)), real unit-quaternion coordinates. For β≥0 positive-coefficient power series is uniformly absolutely convergent, giving cone products. Internal Wilson factor is Θ(e^-β H_+) e^-β H_+. For any bounded complex gauge-invariant plus test f, multiply by Θf f. Integrand belongs to cone with finite fermion degree and uniform gauge series.

Berezin sign: choose site order minus first, reflected partners in same order as plus; any original site-major permutation sign +1 (12 coordinates/site). Half variable count D_h=6N_f divisible by 4 because actual even n. In normalized d_C denominator (−1)^(D/2) Pf(C_f), actual spin Pf(C)=−1 (C14=1, C23=−1); hence Pf(C_f)=(−1)^(3N_f)=+1 and (−1)^(D/2)=+1. Θ of plus top monomial has sign (−1)^(D_h(D_h−1)/2)=+1 from reversal, determinant (det R) per color/site=1. Thus ∫ ΘF F under independent Haar and normalized d_C equals |∫_+ f_top|²≥0 (only top coefficient from each half contributes). Homogeneous F with missing top gives zero. Multiplying e^(A_+) even preserves definite parity for selected crossing terms; termwise integration of gauge series legitimate on compact finite system. Scalar factor L^-6n⁴ positive. Therefore actual all-AP law is RP: E_ap[overline(f∘σ) f]≥0 for all such half functions. Scalar reflection invariance also follows from note15 Q1.c spin reflection S=iγ_n γ5 and flat sign conjugacy (here normal seam fixed under σ); Wilson invariance obvious. This works for every axis with all-AP. Physical spatial periodic seam would leave opposite signs in (5); no direct RP claim for it. Transfer (2),(3) avoids that obstacle.

## 4. Exact even-torus chessboard and arbitrary specified fine plaquettes

Partition coarse grid into 2×2×2×2 cell supertiles, fine side 2L and even tile-grid side n/2 (actual four divides n). Offset in {0,1}⁴ coarse shifts. Reflect across supertile boundaries as above. Block event B_s: some fully INTERNAL fine plaquette chord≥s; orientation-reflection invariant, gauge-invariant. For M_B=(n/2)^4 tiles put p_B=P_ap(all tiles B_s)^(1/M_B). Then P_ap(any k_B prescribed distinct tiles B_s)≤p_B^k_B. For completeness, if s<2 all-tile event has positive probability by choosing one internal plaquette per disjoint tile, one link of chord>s and other three I, open neighborhoods, positive density. If s=2 any fixed plaquette equals −I, conditional Haar fourth link is singleton, probability zero. For s<2, finite patterns labels 1/B_s, value F(pattern)=E(product labels)/p_B^(count B_s). Homogeneous patterns have value 1. Choose maximizing pattern minimizing number of unequal positive-axis adjacent-label bonds. If mixed, select an unequal bond and reflection cut at its boundary, with antipodal cut. RP-CS yields F(pattern)≤sqrt(F(dup plus)F(dup minus)), because copies double each respective count. Both copies maximize. Their combined unequal-edge count equals twice original minus twice unequal edges crossing cuts: internal edges double and across cuts matched mirrored labels agree. At least chosen unequal edge disappears, contradiction to minimality. Thus a maximizing homogeneous pattern has F=1. This argument is valid on any even tile side (count positive oriented bonds even if side two), uses only gauge-invariant products in each half, no independent posterior or power-of-two assumption.

All-tile event gives Wilson energy≥M_B s²/2. N_f=(2L)^4 M_B. Pointwise Pf weight ratio A_max/A_min=(10/γ)^(6N_f). Lower actual global all-AP denominator via product Haar all fine links within chord ε of I; energy≤48 ε² N_f, Haar mass ≥b_ε^(4N_f) with b_ε≥ε³/(12π) for ε≤1. Choose ε=s/[sqrt(192)(2L)^2], energy≤M_B s²/4. This yields

    p_B≤min(1, exp[-βs²/4+(2L)^4(6log(10/γ)+4log(1/b_ε))]).                              (6)

Every fine plaquette wholly internal to one of sixteen shifted tilings: in each coordinate with crossed cell boundary choose shift pairing adjacent cells, independently; wrap handled too. Assign each given plaquette to a shift; ≥k/16 assigned one shift, each tile contains≤6(2L)^4 fine plaquettes. Event implies ≥k/D_g distinct prescribed bad tiles. Chessboard and (3) prove (1). At s=const temp(x) fixed L and β≥u x/2, βs² dominates log x, entropy in (6) O(log x), so p_B≤exp(−βs²/8) eventually. Requiring also 2 C_L≤βs²/(16 D_g) pays uniform spin prefactor once using k≥1, giving

    P_phys(all k large fine plaquettes)≤exp(−βs² k/(16 D_g)).                              (7)

For any fixed canonical source index set T, physical full projected source absolute norm ≤exp(C_src|T|) by `dense_rough_marginal.md` (8),(9), independent of gauge field and unchanged spin structure. Thus multiply (7) by this deterministic cost for its weighted expectation; source kernels are original physical single thermal seam, not all-AP. This source index restriction is not random-field read locality.

## 5. Actual arbitrary native rough-component marginal and precise remainder

Assume previous quantitative local-gap injective lifted-box periods >2R+2, R=(J+4)L, fixed predictor/cutoffs. Recover `weighted_rough_macrotiles` noise classification directly here. Exact physical joint law after V_b→G_b=V_b P_b(U,t)^-1 is original normalized fine Wilson–Majorana law times actual conditional tag law ℓ(U,t) (sum tags 1) times independent one-bond K_β(G)=z_p^-1 exp(−βp price(G))dHaar. Fixed-tag right Haar multiplication, no tag-probability division. Full canonical bare E(U) independent of V,t, so pure noise-event moments factor exactly. For s∈(0,2], K_β{chord≥s}≤p_n(s)=min(1,96π s^-3 exp(−3βp s²/8)) by true normalizer lower ball s/2 and chord²=2 price.

Each actual coarse deep face chord≥τ has either noise bond G on one of its four edges of chord≥τ/8, or fine plaquette in local K_F chord≥

    s_f(τ)=sqrt(2 min(A0_gap,τ²/[8(48RC)^2])/F_*), F_*=6(2R+1)^4,

where A0_gap, C are exactly the pinned quantitative `dense_rough_marginal` §6 comparator constants. Indeed if all four noises <τ/8, branch failure gives E_f>A0_gap; otherwise τ≤48RC sqrt(2 E_f)+Σ_b chord(G_b), thus E_f≥τ²/[8(48RC)^2], and one of ≤F_* actual fine faces carries price≥E_f/F_*. Every flagged site incident to ≥one such face. For k specified distinct coarse sites all flagged, select a noise witness or fine witness per site. At least k/2 sites use one type; choose subset ≤2^k. Each site ≤24 choices incident face and ≤4 coarse noise bonds or ≤F_* fine faces. Each noise witness covers≤24 sites (6 faces ×4); each fine face covers≤24(2R+1)^4 sites by same local box overlap. Hence union bound, independence of exact noises and (7) on prescribed DISTINCT fine faces, yield

    P_joint(all k sites flagged)≤2^k [96^k p_n(τ/8)^(k/48)
       +(24F_*)^k exp(−β s_f(τ)^2 k/[16 D_g·48(2R+1)^4])].                           (8)

At moving τ=temp(x), fixed L,J,p and positive cutoffs, s_f~const τ, both exponential bases →0 because βτ²/log x→∞. This applies to arbitrary shape, including thin components. For any fixed canonical source index T with |T|≤a k, weighted absolute expectation bounded by RHS times exp(a C_src k); no source scaling or factorwise gauge projection. On native max-step graph degree Δ≤80, at most Δ^{2(k−1)} connected sets of size k through a root (deterministic rooted spanning-tree depth-first walk); hence exact rooted flag-component event weighted tails summed over all shapes and sizes, including e^{w k} and any fixed-cost support inflation, decay geometrically sufficiently late. The full physical joint scalar denominator was retained; spin comparison paid both actual denominators. These are genuine annealed estimates, no pointwise fixed-V conclusion. Integration over V cannot be reversed to lower-bound Z(V). Complete source read-support connected log, original forced-cover chart identity, repeated ledger/calendar and generated interacting input remain open. No C15 or #143 completion claimed.

## Independent AI review and formal scope
Fresh_scope_audit independently checked the actual double-cut gauge fixing, Majorana anti-linear reversed Berezin reflection, spin signs, all-AP spin comparison, centered cell reflection and shifted 2L tiles, max-wall proof for arbitrary even grid, and all native witness counts. Independent exact Python replay PASS: 48 spin, 1024 exterior cone/involution, 48 trace winding, 2568 walls, 180 tiling controls. Eight Lean declarations compile exit 0, standard axioms only, checking literal spin crossing identities and finite scalar/graph budget algebra; the actual full reflection positivity, measure, and chessboard proof are source-pinned written analysis. Scope remains bare annealed scalar law plus source-index local absolute budget, not arbitrary fixed V normalized source log, exact forced charts, or effective inputs.
