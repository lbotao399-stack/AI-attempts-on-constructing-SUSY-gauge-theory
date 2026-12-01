# Exact nonperturbative source response of the generated positive history

Issue #143 / PR #208, W5/C15. Human operator Renko6626; OpenAI ChatGPT Dot independent source-pinned research. Immediate immutable input 120cf89d57425ff3fdc9bd1bdc3bf9df42a688a5: generated_history_gaussian_positivity, generated_analytic_local_interaction_closure, literal_air_common_full_reference, source_radius_common_contact_invoice, pauli_block_flat_ward_gate. Actual W5 physical direct odd-L kernels and source signs: n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md (2)–(7),(11) @a901387556ac578738baa8c5e0c5360bcc865656; same pin operator/open_covariance_supplier.md (11),(14),(28). W5 actual complete norm and (41) @8014eea95b68db9e201be6f1b2e8929e86e68a15. Previous stage45_interface_20261124/sources/complete_history_transport.md @41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a §§1,3: the prior coisometric ratio-three history integrates EVERY Majorana variable; not the actual direct contraction retained-terminal history below. Original positive gauge kernels, raw centered nested odd cells, actual tag/forest/Haar gauges and original source normalization fixed. **Strictly positive bare mass m_N>0; fixed max ratio if uniform depth constants claimed.** No uniform critical (m_N→0) conclusion.

**Result.** Exact generated source-free W need not be small to give a bounded complete local source response. Keep the actual positive Pf-tilted full history probability. On each full history the terminal Gaussian and the conditional joint Gaussian of ALL earlier fermions have explicit bounded covariances and mean. The exact covariance transport in the actual noncoisometric direct kernels yields uniformly bounded coefficient-sup spatial row/column constants at a fixed positive bare mass, and a particularly simple late-block inverse. Original source polynomials on an admitted local roster can be evaluated through the entire generated history at their actual radii via one uniform conditional Wick/shift bound. Pure original linear-source local polynomials, their body-one inverses and logs have a compact complete price exponential in O(N log(1+A)) for N actual local external tags and quadratic price A, not ambient volume. Explicit field-radius tests are sufficient, not numerical original radius claims. Full history dependence is NOT terminal V locality: missing connected history-law conditional estimates remain separate. This is an additional genuinely generated input result (not arbitrary independent W, not another flat Ward gate), not W5 (41) closure or #145 transport.

## 1. Actual positive retained-terminal history and the exact covariance recursion

Use the literal original direct Gaussian kernel at each step i of the actually generated history, ratio L_i>=3 and raw transported path contraction Q_i(U_i), with spin/color charges C_i in the unchanged oriented d_C convention. Q_i is spin trivial, real, maps only its centered fine cell to its single coarse root, and each fine-site block in that row has op norm <= L_i^-2 (L_i^-2 times the actual average of orthogonal adjoint transporters); hence

    ||Q_i||_op<=1,   A_row(Q_i)<=L_i²,   A_col(Q_i)<=L_i^-2.        (1)

Here spatial rows are full fine-site spin/color block op norm SUMS, not a scalar operator norm. These bounds hold coefficientwise sup over real compact fields before sum, because every possible block has the uniform fixed upper envelope and the unique parent. Actual oriented seam factors do not change absolute bounds. In particular Q_i^TQ_i has site row/col sum <=1; it stays within one outgoing cell. No Q_i Q_i^T=1 assumption for curved fields. The actual generated history x=U_0,...,U_t=V is the source-free mixture of generated_history_gaussian_positivity (1)–(5); m_N>0 ensures strict Pf positivity for every history. Denote its actual operators D_i^h and M_i^h=D_i^h+Q_i^TQ_i and positive density b_i^h (h as a superscript means history, not the field radius). No replacement of the original actual scalar body or law. Recall actual Schur accretivity Re D_i^h>=δ_* I, δ_*=min(m_N,2)>0, all i at fixed m_N.

Let S_i=(D_i^h)^-1 be the inverse WITHOUT charge; physical covariance is G_i=S_i C_i^-1. Woodbury, valid without positivity or invertibility of Q Q^T, gives exactly on each history

    S_(i+1) = L_i^-1 [I+Q_i S_i Q_i^T].                            (2)

Proof: multiply (I-Q M^-1 Q^T)(I+Q S Q^T); since M S=I+Q^T Q S, M^-1+M^-1 Q^TQ S=S. The product is identity, hence inverse at finite dimension. This is the actual Schur law inverted, not an independent momentum-scale approximation.

For r<=i write b_(i,r)=prod_(j=r)^(i-1)L_j, b_(i,i)=1, b_i=b_(i,0), and P_(i,r)=Q_(i-1)...Q_r (identity at i=r). The actual centered odd-lattice parent maps compose into the nested b_(i,r)-cells, each earlier fine site with unique final parent. P_(i,r) entries have op <=b_(i,r)^-2 (unique intermediate cell addresses, all path averages already grouped in each local block), row/col <=b_(i,r)^2 and b_(i,r)^-2. Distinct final-cell rows use disjoint earlier field sites. Unroll (2):

    S_i=N_i+E_i,
    N_i=sum_(r=1)^i b_(i,r-1)^-1 P_(i,r) P_(i,r)^T,
    E_i=b_i^-1 P_(i,0) S_0 P_(i,0)^T.                             (3)

All indices are actual history levels; N_0=0, E_0=S_0. In particular the last term in N_i is L_(i-1)^-1 I. Each P P^T in N_i is SITE DIAGONAL on the current lattice, real symmetric positive semidefinite and spin trivial, ||P||<=1. Consequently for i>=1

    L_(i-1)^-1 I <= N_i <= [sum_(r=1)^i b_(i,r-1)^-1] I <= I/2.    (4)

The finite series bound uses L_j>=3, no number-of-levels factor. E_i is not necessarily diagonal or Hermitian; Re S_0>=0 because Re D_0>=m_N I and Re D_0^-1=D_0^{-*}(Re D_0)D_0^-1. Hence Re E_i>=0 and Re S_i>=L_(i-1)^-1 I. This does not claim unknown generated canonical inverse equals an average of S_i; the operators in (2)–(4) are history-specific and kept inside the actual mixture.

## 2. Complete history coefficient-sup spatial rows; positive mass explicit

Spatial metric d_i is the periodic max-distance in units of level-i sites. For the exact composed parent, any original lattice axis step changes parent by at most one axis step, and directly nested coordinate boxes give the sharper bound d_i(parent_i u,parent_i v)<=d_0(u,v)/b_i+1. In particular d_i<=d_0 for distinct u,v (follow actual coordinate shortest displacement; nearest centered integer cell map is 1-Lipschitz, also for periodic distance). The same holds between any two history levels. Thus using the aggregated P_(i,0), NOT paying a new endpoint support/metric factor at each scale, preserves a fixed independent exponential metric reserve.

At m_N>0, actual bare S_0=D_W^-1 has a genuine uniform coefficient-sup spatial exponential row/column bound A_0^α at some α>0. For completeness this follows from Re D_W>=m_N I, fixed finite nearest-neighbor range and fixed norm M_0 at that bare mass (bounded Wilson coefficients). Choose t=m_N/M_0², so ||I−t D_W||<=sqrt(1−m_N²/M_0²)<1 (trivial exact identity case handled separately); group a fixed number s powers until block absolute row census (2s+1)^4 r^s<1/2. Each grouped entry reads its whole actual ball radius s+1 and has op<=r^s; a smaller independent exp(raw length) reserve keeps strict. Thus both genuine raw word coefficient-sup row/column and rooted/Hit at fixed native w are finite (choose s larger if needed, B>=s+1 late). This is the same grouped-word logic as actual W5 bare supplier but at a strictly positive fixed bare mass, not its signed critical calendar. It can also be proved by weighted conjugation below. All coefficients here and henceforth uniformly bounded separately BEFORE sum across compact histories.

Specifically multiply the two actual endpoint P blocks in E_i using the explicit uniform bound b_i^-2 EACH. For a fixed terminal x sum over b_i^4 original u in its nested cell, all v and unique terminal y. The product b_i^4 b_i^-4 cancels. The metric weight exp(α d_i(x,y))<=exp(α d_0(u,v)). Therefore

    A_α(E_i)<= A_0^α/b_i,
    A_α(S_i)<= 1/2 + A_0^α/b_i     (i>=1).                       (5)

Same column estimate by reversal of the sums. This is a uniform coefficient-sup estimate, not sup of a pointwise sum. For cross-level P rows include the given explicit b_(i,r) factors. Full history projected support is also available for (3): N_i's determining reads (every actual earlier Q path in that nested cell) project to one current site and may be grouped there. For E_i use all bare S_0 raw word supports and the two nested P endpoint cells; all actual earlier gauge-link reads are retained as history variables, projected to their level-i parent sites. Projection of an original connected B-ball cover is contained in a same-radius connected cover centered at projected sites (parent 1-Lipschitz, adjacent centers project equal or adjacent). If a projected word hits root o, some original site in its full b_i-cell hits the original bare word (endpoints already included). Sum over at most b_i^4 fine roots, pay endpoint block factors b_i^-4 and prefactor b_i^-1. Thus the native history-PROJECTED rooted E_i bound is <=B_0^w/b_i with genuine bare B_0^w; site-diagonal N_i has native singleton bill <=e^w/2 per site in site-block convention. No claim these polynomials are functions of only the terminal gauge V; their determining variables are in the entire original history. No ordered derivatives of a posterior probability asserted.

For all i, including early i with b_i small, one obtains entrywise inverse row bounds without using the late smallness. Here is an explicit uniform argument. Fix L_max bounding the actual chosen ratios if a depth-uniform constant is desired; otherwise retain each actual L_(i-1) in the estimates. Let A*=1/2+A_0^α, a=1/L_max. Then Re S_i>=a I, and A_α(S_i)<=A*. At fixed column site z let W_z(x)=exp(θ d_i(x,z)) scalar on its spin/color block, θ<=α. The coefficient absolute row/column of W_z S_i W_z^-1−S_i is <=(θ/α) A* by triangle for d_i and convexity e^(θd)−1 <=(θ/α)(e^(αd)−1). Schur bounds the operator perturbation by the same. Choose θ<=α a/(2 A*) (also <=α/2), then ||(W_z S_i W_z^-1)^-1||<=2/a by genuine accretive inverse and Neumann perturbation. In particular

    sup_history ||(D_i^h)_(xz)|| <= (2/a) exp(-θ d_i(x,z)),         (6)

uniform over all real compact histories, levels and periods at fixed m_N,L_max. The row AND column coefficient-sup sums at metric θ/2 are bounded by a finite constant D_* using the 4D shell census. This does NOT identify complete variable reads of the inverse entries: (6) is an endpoint row price, while the raw history determining-word price is explicit for S_i in (3). Bare D_0 itself has bounded local rows. For arbitrary actual very early histories no unsupported native gauge-input invoice for D_i is deduced from (6).

For a late block with b_i>=4 A_0^0, (5) gives A_0(S_i)<=3/4, and (1) implies A_0(S_i Q_i^TQ_i)<=3/4. Hence the actual next fluctuation inverse admits the supported HISTORY word algebra and genuine scalar endpoint row bound

    (M_i^h)^-1 = sum_(n>=0) (-S_i Q_i^TQ_i)^n S_i,
    A_0((M_i^h)^-1)<=3.                                         (7)

Metric version uses next parent metric, so Q_i^TQ_i does not spend it. For a genuine native HISTORY-PROJECTED inverse invoice, take C_0 at least the actual UNCOLLECTED absolute row/col of the grouped bare S_0 alphabet at zero metric (finite as above), and require b_i>=4 C_0. Use the exact grouped onsite N_i term and individually labelled transported bare words E_i. The same bound 1/2+C_0/b_i<=3/4 now applies to this positive raw alphabet, not only collected entries. Give each actual bare grouped word its additive axis-length upper bound ell>=1; its full read support lies in a fixed thickened walk. Project it through the aggregated parent, which only decreases axis distances; the grouped endpoint P determining cells project to the endpoint sites. N_i is a singleton read in this projected history geometry. Each Q_i^TQ_i label stays within one next parent, with full actual Q read support there. The positive raw row at a sufficiently small fixed exponential raw-length reserve sigma is uniformly finite, by the bare grouped reserve and the same b_i^4 cancellation. Hölder interpolation from raw zero-reserve row<=3/4 gives a fixed smaller xi>0 at which the positive raw word row of S_i Q_i^TQ_i is still strictly <1. Its unweighted full rooted raw reserve is finite by the previous projected root sum and actual fixed L_max census. All concatenated words have a connected walk of total additive length, full support in a fixed thickening (use the next parent metric, including Q_i cell paths). At sufficiently late B, mark the walk every floor(B/2) vertices as deterministic_flag_common_gate: the whole cover costs at most exp(w) exp(3w total_length/B), absorbed by xi after B>=3w/xi (and B sufficiently larger than the fixed thickening). Pay one setup for the whole walk, not one exp(w) per letter. With a spare portion of xi, mark one primitive rooted hit and use strict geometric sums to give genuine uniform native complete row and root words of (7) in the full projected history. Likewise when b_(i-1)>=4 C_0, write D_i^h=(I+N_i^-1 E_i)^-1 N_i^-1; N_i^-1 is an actual grouped onsite function with norm<=L_(i-1), and the raw nonlocal row <=L_(i-1) C_0/b_i=C_0/b_(i-1)<=1/4. The identical walk reserve yields complete native HISTORY-projected D_i^h words in this late range. These inverse words use all underlying earlier gauge data, not just terminal V; in particular a local projected support is not a terminal LocalOn receipt. The original critical calendar may not supply the needed b_i/C_0 or w/B margins at varying m_N. In particular an O(1) row, independently of canonical generated W, is established on all late true histories. For early blocks use (6) plus Q_i^TQ_i local row to get an exponential metric bound on M_i, and identical weighted conjugation at its actual accretive gap δ_* (from generated_history_gaussian_positivity) to obtain entrywise finite row/column M_i^-1. With fixed L_max and m_N these are uniform across levels; if L varies keep explicit constants. No small mass claim is hidden.

## 3. One ACTUAL joint Gaussian over the entire finite history with terminal field retained

Do not independently integrate each source insertion on its own normalized history. At fixed real full gauge history write the exact normalized Berezin noise change of variables

    lambda_0 = bare field,
    xi_r = lambda_r − L_(r-1)^-1/2 Q_(r-1) lambda_(r-1), r>=1.

The transformation is lower triangular unit diagonal on the full Majorana field variables, preserving the oriented differential (actual signed Pf convention). Before fixing lambda_t=chi, the joint formal Gaussian separates into the bare normalized Gaussian with covariance S_0 C_0^-1 and independent Berezin noises with covariance L_(r-1)^-1 C_r^-1. This is solely an exterior Gaussian identity, NOT a positive random-variable law for fermions. Let T_(i,r)=b_(i,r)^-1/2 P_(i,r) for i>=r, zero otherwise. Then lambda_i=sum_(r<=i) T_(i,r) xi_r (xi_0=lambda_0). The full skew covariance H of all levels is

    H_ij = sum_(r<=min(i,j)) T_(i,r) G_noise,r T_(j,r)^T,
    G_noise,0=S_0 C_0^-1, G_noise,r=L_(r-1)^-1 C_r^-1.             (8)

In particular H_ii=S_i C_i^-1 by (2); for i<=j H_ij=S_i C_i^-1 T_(j,i)^T, and reverse by skew transpose. This is the direct noncoisometric counterpart of the older coisometric all-integrated stage45 history contacts. No assumption the repeated direct odd-L Q matrices compose into a coisometric direct kernel at product ratio.

The operator norm of the lower triangular transfer matrix T on the direct Hilbert sum over levels is <=1/(1−3^-1/2): each block op<=3^(-(i-r)/2), and row/col over the LEVEL index sum this geometric series. Noise diagonal matrix op<=s0=max(m_N^-1,1/3). Thus

    ||H|| <= C_H=s0/(1−3^-1/2)^2,                                (9)

independent volume and number of steps at fixed m_N. Note physical covariance H includes charge C^-1; its op does not equal an uncharged row convention.

Let I denote all levels strictly before t. For the actual terminal retained chi at level t, the precise conditional skew covariance and odd mean of the original earlier variables are

    H^c=H_II−H_It H_tt^-1 H_tI,
    mu=H_It H_tt^-1 chi.                                         (10)

These are exact Gaussian completion, not a probability conditioning of a Grassmann variable. To see signs, partition the full skew precision H^-1=A into I,t; the shifted field is lambda_I'=lambda_I + A_II^-1 A_It chi. Block inverse identity gives A_II^-1=H^c and −A_II^-1 A_It=H_It H_tt^-1 (H_tt invertible by (4)). Cross-term cancellation preserves the actual left-source convention. Joint fixed-history scalar prefactor and terminal quadratic are exactly the b_t^h and D_t^h of the prior positive generated history identity. All residual earlier fields share this ONE Gaussian Wick, including all different levels.

The actual uncharged mean block simplifies because the real spin-trivial maps intertwine C:

    (H_It H_tt^-1)_i = S_i T_(t,i)^T D_t^h (i<t).                 (11)

For each earlier field slot its absolute coefficient row in the original retained chi, with prescribed retained radii bounded by h_* at level t, is at most

    M_i = sqrt(12) h_* A_i D_* b_(t,i)^(-5/2),                    (12)

where A_i=A_0(S_i) (use uniform sup 1/2+A_0^α), D_* is the genuine row price from (6), and the transpose of actual P_(t,i) has unique parent row bound b_(t,i)^-2. Conversion from full site-block op sum to row sum of one original scalar field coordinate costs at most sqrt(12), once. Could use the exact smaller bound at actual weights; no assumption h_* small. All mean coefficients controlled sup-before-sum via the genuine products. At fixed L_max and m_N, C_t D_t has op<=L_(t-1)(1+δ_*^-1) by actual Schur formula and ||Q||<=1. Thus

    ||H^c|| <= C_c=C_H+C_H² L_(t-1)(1+δ_*^-1).                   (13)

This is uniform depth and volume for bounded actual ratios and fixed positive m_N. Nonuniform source weights and actual level-dependent L retain their explicit constants.

## 4. Actual complete arbitrary-polynomial local response at the given radii

Choose ANY genuine local original source/field roster (at any represented levels), with all actual source coefficients and supports retained. A finite terminal retained-generator restriction Y means set other original chi generators to zero only for extraction: multiplication and full Berezin/Wick never consume external chi. No renaming or shrinking source weights. Use the actual norm |F|_(H_i,h,ρ) of its polynomial insertion F(historical gauge data,lambda_I;chi,eta,J): coefficient-sup before sum, original per-tag odd and ordinary commuting radii, and given incoming field radii H_i at each represented level. Ordinary commuting sources J may be finite or an actually declared absolutely summable analytic coefficient family, with full norm at their prescribed radii finite. No general J logarithm or radius enlargement inferred. Require the literal numerical actual field-radius test

    H_i >= sqrt(C_c)+ M_i.                                       (14)

This is a sufficient admission at those SAME original radii, not a choice of a new H_i or smaller physical rho. If it fails, no bound at the same field radius is proved by this test.

The complete conditional joint Wick-and-shift operator from (10) is bounded by one in this input/output norm. For a monomial of p distinct original earlier scalar field slots (possibly spanning many history levels), expand each field into lambda'_I+mu. A subset S of unshifted slots has expectation zero if |S| odd and otherwise Pf(H^c_SS) in the original Gaussian sign convention. The compression has operator norm <= C_c; determinant bound |det B|<=||B||^{|S|} and Pf²=det give |Pf(H^c_SS)|<=C_c^{|S|/2}. This loses no (p−1)!! factor, independently of the number of slots in the entire history. Shifted fields carry their genuine full coefficient-sup row bounds M_i from (12). Summing over subsets before absolute over output coefficients bounds the monomial by the product over its p slots of (sqrt(C_c)+M_(level)), retaining exterior signs/collisions and all ordinary J coefficients by submultiplicativity. Each Pf entry is one coefficient with uniform op envelope; each shifted polynomial already has a coefficientwise row envelope. Thus this proves the desired stronger sup-before-sum inequality, not a bound on pointwise norm followed by illicit interchange of sup/sum. By linearity and absolute exhaustion,

    ||Wick_(H^c,mu) F||_(h,rho;sup history) <= ||F||_(H_i,h,rho;sup history).   (15)

No separate Wick of distinct source marks. For the actual original canonical linear source rows at any represented level, all simultaneous contacts are exactly

    Wick exp(eta^T F_lin lambda_I)
       = exp(eta^T F_lin mu − eta^T F_lin H^c F_lin^T eta/2).    (16)

This uses the same original left-source sign as W5 (6),(7), includes all cross-level, retained-eta and eta-eta terms, and assumes the actual F_lin row/support/weights paid (physical Ward d/g normalizations not replaced). Nonlinear/cubic, one original Q mark and mixed spectator polynomials are instead retained whole in (15); no arbitrary current source norm inferred from its formal existence.

Now perform the genuine positive **same-history** averaging at fixed terminal V. With π_(t,V)=b_t^h/ρ_t(V) the exact generated source-free positive history probability, the actual polynomial with any such original insertion is exactly

    Q_{t,F}(V,chi,eta,J)
       = E_(π_(t,V)) [exp(-chi^T C_t D_t^h chi/2) Wick_(H^c,mu) F].        (17)

All earlier-level fermions and gauge data integrated in their original order by Fubini, scalar denominator ρ_t actual source-free history; no division by signed factors or hypothetical generated W measure. The actual source-free generated interaction is fully included in the history probability, not approximated as small W. If F|eta,J,chi=0=1 as a polynomial in the earlier fields (usual inserted physical source exponent), Q has original scalar body1. For arbitrary source-independent additional interacting F, (17) is a LINEAR normalized-by-source-free-body insertion; division by its own scalar body requires its actual nonzero lower, not inferred from (15). In particular this does not admit an arbitrary independently supplied interacting W not equal to the exact generated bare history.

On the chosen terminal roster of N_chi original scalar tags, using (6) and actual h_* weights, the restricted exponent -chi^T C_t D_t^h chi/2 has uniform complete coefficient norm <=A_chi=6 h_*² D_* N_chi (safe fixed spin factor including both antisymmetric terms). Its exponential even polynomial has degree-2j coefficient norm <=A_chi^j/j!; finite truncation at floor(N_chi/2). Positive same-law averaging and triangle in (17) give

    ||res_Y Q_{t,F}||_(h,rho) <= exp(A_chi) ||res_Y F||_(H_i,h,rho;sup history).    (18)

Actual sup over all terminal V still moves inside the coefficientwise history envelope because π is normalized positive at each V and uniform coefficient envelopes were established. If only finite local chi/source counts in a selected packet/support, (18) is volume independent even at extensive underlying generated W and arbitrary depth; no assumption of small incoming generated W. This supplies a genuine compact coefficient price for the original exact selected local source restriction, useful for the compact-tail receipt in generated_analytic_local_interaction_closure on that exact same law. It does not prove its local analytic smallness/homotopy or joint contour input at generated effective mass.

## 5. Local linear-source logarithm, inverse and actual compact fee

For any actual finite original odd linear-source roster (retained chi and earlier eta; no arbitrary commuting source inverse), each fixed-history Q_{t,F} integrand of (17), with F=exp(eta^T F_lin lambda_I), is exactly exp(E_h), with homogeneous external source degree two from (16) and retained term. Let N be the total distinct original odd generator count of this roster and A a genuine uniform degree-two complete coefficient-sup price. For example the retained term A_chi above; mixed η term from (12) times actual source row coefficient sum, and η² from (13): if each original tag a has actual linear field coefficient vector f_a of uniformly bounded Euclidean norm J_a over the full represented fields, pair price ≤C_c J_a J_b, so η² norm ≤ C_c (sum_a ρ_a J_a)^2/2, coefficientwise. This uses no arbitrary smallness, and keeps all original couplings. If a local roster has O(B^4) tags with polynomial-B/beta field/map constants then A polynomial in B,beta. Unbounded smeared support or arbitrary transported map requires its own actual J_a/mean row receipt.

The exact averaged body-one polynomial Q=E_π exp(E_h) at this roster has degree-2j coefficient norm B_j<=A^j/j! by genuine positive average and coefficientwise multiplication BEFORE sup. Since max external degree N, put p=floor(N/2). The formal nonnegative degree majorant X(z)=exp(Az)−1 for Q−1 dominates coefficientwise in grade. For 0<s=1/[2(1+A)], X(s)<=exp(1/2)−1<1. The finite inverse and log of Q have positive absolute coefficient majorants respectively Σ_(m>=0) X^m and Σ_(m>=1) X^m/m≤Σ_(m>=1) X^m. Evaluating these nonnegative series at s bounds every degree-j coefficient by C s^-j with C=[2−exp(1/2)]^-1. Therefore

    ||Q||, ||Q^-1||, ||log Q|| <= C' [1+2(1+A)]^(p+1),            (19)

at the original prescribed physical weights. Q and Q^-1 are exact body-one polynomials on the original finite roster, no small norm assumption or discarded high degree. The same bound applies if the actual fixed-history charge symmetry reorganizes those coefficients; no issue with signed source coefficients because norm before average. Compact log fee for the exact local polynomial, its inverse or a ratio with another separately admitted body-one local reference is O(N log(2+A)), not O(N² log(2+A)). When N=O(B^4), A polynomial beta at the stated actual stage, this is O(B^4 log beta), the shape of prior cold owner compact fee. This is a bound for EXACT LOCAL ROSTER POLYNOMIAL values, not a fee to exponentiate an arbitrary large collected log coefficient again. It does not show the roster's dependence on terminal V is genuinely local or its log is the exact selected covered local W5 activity; that is an additional determining-read and connected ownership receipt. It can fill a real compact SUP bound in an already justified same-law local roster of the actual generated history, not buy a new packet or anomaly.

A genuine large source-transport price still exists even at flat. The actual physical direct transition on each fine cell is L^-1/2 Q; at V=I each fine-site coefficient is exactly L^-5/2 I and there are L^4 distinct fine sites in that output cell. Thus the ORIGINAL scalar-coordinate row weighted by equal fixed per-slot radius r across those distinct incoming generators is exactly L^(3/2) r, and across actual nested flat steps exactly b_(i,r)^(3/2) r. Its operator norm is <=b_(i,r)^-1/2, but the complete coefficient radius price grows in the opposite direction. This is an exact source-linear transport dilation, not a claim the total connected normalized source response cannot have further cancellations with its true contacts. Full mixed map/radius transport and near-zero sectors remain #145 (issue text requires all original polynomials at declared radius; neither it nor W5 (2),(28) supplies actual missing numerical radius). We have not chosen any new physical weight to hide this factor.

**Scope.** Actual generated trajectory from the original bare positive mass and all exact direct kernels only. Independent source polynomials at represented levels may be non-small if their true norms at given (14) are finite; canonical generated source-free W is handled exactly by history probability without a smallness assumption. Negative mass, critical mass tending to zero, infinite-depth uniform calendar with unbounded ratios, genuine all-compact arbitrary effective W and source-independent extra W not equal to actual history, terminal V LocalOn, uniform posterior history mixing and #144 remain unproved. Pointwise positivity or covariance row in full histories cannot be used as a terminal native support claim; even a diagonal history Gaussian precision can fluctuate jointly across distant sites and generate correlated terminal log coefficients. No new regulator, source normalization or official criterion.

## Verification and independent review

Executed isolated Lean 4.36.0 / Mathlib 4.36.0:
`cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean ../../cliff40-09/GeneratedHistorySourceResponse.lean`, exit 0, no warnings. Nine declarations schur_inverse, noise_margin, nested_row, late_cov_gate, inverse_budget, conditional_mean, weighted_extract, slot_split, flat_dilation. Exact inverse and conditional mean use only propext; other declarations print only standard propext/Classical.choice/Quot.sound. No sorryAx. These verify finite algebra and coefficient/row arithmetic, not the full physical compact gauge mixture and lattice support proof.

`python3 -I -B cliff40-09/verify_generated_history_source_response.py`, exit 0: 70 exact reduced-spin noncoisometric multi-level Gaussian history covariance/retained Schur controls; 65 complete original ordered linear mixed-source Berezin contacts and 65 nonlinear same-field cubic-source Berezin checks; 180 exact positive-mixture local grade/inverse/log bounds; 400 nested noise/row cancellation/late gate and flat radius dilation arithmetic controls. All rational, total 780 fixture checks, no numerical physical lattice simulation or unspecified source radius evaluation.

Independent Astra_referee full mathematical/source review PASS §§1–5, including exact W5 retained-terminal signs and source normalization, original nested Q support, early positive-mass exponential conjugation row constants, actual late projected native word reserve, joint conditional noise and Pf determinant price, positive same-history coefficient-sup source law and finite local graded compact fee with terminal locality scope. Independent final Lean9 exit0 and exact Python full replay PASS. Internal independent AI review, not human refereeing.
