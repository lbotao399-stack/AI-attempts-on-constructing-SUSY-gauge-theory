# Actual auxiliary smooth lift: exact Jensen norm loss, gradient contraction, segmented row renewal (Dec31)

A conditional actual high-scale smooth auxiliary row source, NOT true effective overlap Schur or physical measured ternary row. Uses literal original stationary §1 smooth comparison S (four centered L-boxes with L^{3/2}, actual unitary adjoint paths, AP signs), overlap_occupied_repair_dec24.md §3 (fixed local raw fine/coarse/noise tests; no repair when sufficiently small; comparison to copied coarse transport (3)), primary §7.1 actual mean/fallback and Lemma10.1. Uses U13 accepted positive scalar path budget and B1 simultaneous actual magnitude time marks; full actual marked/generated source remains conditional, fixed-volume normalization. Goal genuine lower norm on fixed high-start row or small-gradient local input, not general Gram eigenvalue or physical gap.

## 1. One-step exact normalized lift and variance

For coarse field V at level j-1 and actual fine U at j, write smooth column S_{y,x}=L^{3/2} w(x−Ly) average_pi A_{y,x,pi}^* with unitary adjoint transport A from coarse root y to fine x (including exact AP spin signs; any compatible repaired values still unitary). Set T=√L S†. Then
 (Tv)(x)=L^-2 Σ_{y,pi} p_x(y,pi) A_{y,x,pi} v(y),
 p_x=L⁴ w(x−Ly)/#orders, Σ_{y,pi}p_x=1 by uniform centered residue, Σ_{x,pi}p_x(y,pi)=L⁴. Physical orientations on cover retained. Thus positive scalar Markov upper bound
 |Tv(x)|² ≤ Σ_y w(x−Ly)|v(y)|²=: (P|v|²)(x),
 and Σ_x P|v|²=||v||². Exact Jensen loss
 ||v||²−||Tv||² = L^-4 Σ_x Var_{p_x}(A_{y,x,pi}v(y)),
 Var=½Σ_{pairs}p p'|A v−A'v'|².
No cancellation or frame independence assumed.

Let e_y be sum of actual raw fine plaquette chords, coarse plaquette chords and actual coarse discrepancy/noise bonds in a sufficiently enlarged FIXED local halo around root y, containing all pairs of root neighborhoods reading a common fine x and actual Repair(3) windows. e_y bounded by C_L, e_y²≤C_L sum local squared chords/noise. For any two such root/path pairs y,y′ to same x, pick literal coarse coordinate path y→y′ in bounded number C_J of steps. Actual corresponding fine paths and coarse lift compare by finite loop sorting and actual Q versus straight raw root path: on small required raw tests Repair §3 ensures no repair, actual predictor/minimizing root frame/line comparison gives O_L(e_y+e_y′) chord, and actual V noise adds same. Any offcap repair case with e_y large enough (fixed t_rep etc) satisfies same upper bound by group diameter≤2 and larger C_L. Thus
 |A_y v_y−A_y' v_y'| ≤ Σ_{coarse path}|∇_V v| + C_L (e_y |v_y|+e_y'|v_y'|)
with enlarged halo anchors chosen once, possibly assign all e error to one endpoint and enlarge its e. AP signs agree for local covering loops; include them in actual coarse/fine covariant differences. Paths in nonwrapping fixed cover or explicit same lifted endpoints.

Square and sum pair probabilities: number of candidate coarse roots near fine x bounded C_J independent L, coarse path length bounded C_J, each coarse location has O_J(L⁴) such fine x, and p≤C_J. Hence exact loss estimate
 0≤||v||²−||Tv||² ≤ C_J ||∇_V v||² + C_L Σ_y e_y² |v_y|².          (A)
Constants on gradient term only scalar local overlap in coarse units, independent L (fixed # four boxes, J). Curvature/noise coefficient C_L can grow fixed L. No global smallness assumed in inequality; only effects local e.

## 2. Fine gradient contraction on same actual path

Compare neighboring fine x,x+i in actual covariant ∇_U (vector at x+i brought to x by actual raw fine link with AP sign). For p_x weights, four-box convolution gives exact |w(x+i−Ly)−w(x−Ly)|≤C L^-5: one-coordinate discrete derivative of centered uniform box has ℓ1=2/L, convolve remaining probabilities with sup L^-1 along that coordinate and L^-1 each other coordinate. Hence |p_{x+i}(y)−p_x(y)|≤C/L; their difference sums to zero over y and paths (same order fractions). Candidate root union bounded C_J.

Split normalized lift gradient into weight difference and transport difference:
 L^-2 Σ (p_{x+i}−p_x) [transport from y to x+i brought to x] v_y
 + L^-2 Σ p_x [transport y→x+i brought to x − transport y→x] v_y.
First term subtract common reference root/path vector (sum weight difference0); compare roots by same bounded coarse path plus actual local raw e as in §1. Absolute bound C L^-3 [Σ local |∇_V v| + C_LΣ local e_y|v_y|].
Second term same root/order two neighboring fine endpoints, close loop with actual fine link, bounded local raw face/repair comparison O_L(e_y); absolute ≤C_L L^-2 Σ local p_x e_y|v_y|. Include AP signs. Compare same order for p_x and p_{x+i}; if weight absent one endpoint, zero and first term handles. Sum squared over x,i with fixed coarse multiplicity O(L⁴), yielding
 ||∇_U Tv||² ≤ a ||∇_V v||²+C_L Σ_y e_y²|v_y|²,  a=C_J L^-2.       (B)
Choose original fixed L sufficiently large for a<1/4, as parameter qualification; cannot retune arbitrary already frozen L without verifying constant. All gradient term constants independent L by coarse path length/weight derivative; actual holonomy/repaired comparison costs only e term. Raw coarse and fine covariant differences are same physical links at respective scales, not stationary replacement.

## 3. Segmented path roughness with actual start mass (no assumed conditional tails)

Iterate T from a deterministic HIGH starting coarse level s with comparison β_s≥T0 large, toward finer N (coarse-to-fine application of B_s†). Either initial v0 deterministic fixed support and small relative gradient G0/||v0||²≤κ, or one fixed δ at a root handled below. For each step j set v_{j+1}=T_j v_j, scalar Markov P_j, E_j=Σ e_{j,y}²|v_j(y)|², G_j=||∇v_j||². Pointwise |v_j|²≤P_{j-1}...P_s |v0|²; all P probabilities deterministic scalar box weights, no gauge conditioning. E_j compares local physical halos at actual path root y.

Partition high levels into K contiguous deterministic segments with Σ (τ_j²+1/β_j) per segment≤ε/C_L (take greedy, high T0 ensures each step small); K≤Cε^-1 S_N² logN+1=N^{o(1)}. For EACH deterministic scalar path in a given segment, actual cumulative squared local raw/noise budget Σ e_j²≤ε except probability p(T0)≤exp(CV0−c_ε sqrt(T0) S(T0)), by B1 joint magnitude time mark plus actual ordinary radial tilt, taking deterministic below-threshold part <ε/2. No union over backward ancestors. Let B_seg be scalar probability mass, starting from deterministic |v0|²/||v0||² and propagated from s, of paths whose segment roughness>ε. Deterministic weights and Tonelli give E B_seg≤p(T0), uniform starting support/positions (fixed normalized v0). Markov B_seg≤sqrt p(T0) simultaneously all K segments except prob≤K sqrt p. If deterministic support of v0 may be a finite known packet and vector adapted with arbitrary color, can instead union over scalar starting point masses (packet count factor) to ensure same bound for any initial scalar distribution on that support; no global lattice union.

For actual segment start v_k, its scalar mass |v_k|² dominated pointwise by scalar propagation from |v0|². Apply P forward within segment to mass |v_k|²: paths with roughness≤ε contribute total E_seg=Σ_j E_j≤ε||v_k||² there; bad path contribution bounded by absolute B_seg||v0||² times worst C_L length≤C_L N. Thus on above high-prob event,
 E_seg≤ε||v_k||²+C_L N sqrt(p(T0))||v0||².                      (C)
This is key actual START mass, not replacing it by unrelated fixed scalar distribution in the good term. No conditional future hard probability needed; actual bad term absolute from deterministic path and original positive magnitude law.

## 4. Bootstrap norm and relative gradient

From (B), over segment length ℓ≥1,
 Σ_j G_j ≤(G_k+C_L E_seg)/(1−a),
 G_end ≤ a^ℓ G_k+C_L E_seg.
From (A), total norm squared loss≤C_J ΣG_j+C_L E_seg. Choose κ>0 small so C_J κ/(1−a)≤1/8, then ε small so all E_seg effects at relative cost≤κ/8 and norm loss≤1/8. Suppose G_k≤κ||v_k||² and ||v_k||²≥c0 2^-K ||v0||². If C_L N sqrt p(T0)·c0^-1 2^K≤ε, second term in (C) negligible, E_seg≤2ε||v_k||². Hence ||v_end||²≥½||v_k||² and
 G_end/||v_end||² ≤2aκ+4C_Lε≤κ
by a<1/4 and small ε. Induct K segments; norm lower c0 2^-K||v0||² and gradient ratio remains small. Condition on bad mass true for T0=N^η any fixed η>0 with selected terminal physical V0=o(sqrt T0 S), as K=N^o, log N negligible. No hidden uniform good geometry. Exceptional probability K sqrt p (plus initial below), same actual law and conditional upstream.

For v0 single δ_y color/spin normalized, initial relative gradient not small. Handle first actual lift on fixed support: one root path transports to each fine x, all alternate coordinate paths differ only bounded local loops; if small e_y, no repair and transported vectors differ by O(e_y), so averaged vector norm≥sqrt(1−C e_y²)||v0||. Then ||T v0||²≥L⁴Σ_x w²(1−C e_y²)≥c0>0 uniformly L (support size≤C L⁴, Cauchy). Gradient bound (B) ≤a C+ C_L e_y². Choose L sufficiently large (a small relative to c0 κ) and fixed tiny e_y threshold; actual local hard raw/noise tail pays failure. Then first lifted vector satisfies bootstrap start. This gives fixed high-start auxiliary row lower norm
 ||B_{s}^{†} δ_y||² ≥ L^{−(N−s)} exp(−N^{o(1)}) × exp(Σ real fitted z_j factors)
with high probability under conditional true marked source (or bounds using E_N). Spin/color fixed finite dimension, same orientation; no extrapolation arbitrary low starting s with many low-precision stages before T0.

Scope: this is norm/relative gradient renewal of genuine auxiliary smooth rows or initially small-gradient local vectors, not physical effective GW/Schur, and not full Gram lower on arbitrary spectral subspaces. Nonlocal mass projector/low angular matching still needs actual physical source. Actual complete generated/owner probability and fixed reference volume upstream, L constant verification, high-start level prerequisite explicit. No score.
## Fixed initial smoothing prefix (U13 peer alternative)
If one lift is insufficient to initialize the small relative gradient, take fixed k0 high-start steps before the long segments. At flat, normalized composite T product of four-box columns has exact scalar endpoint weight p_M^{*4}, M=L^{k0}; its row Gram on ANY coarse vector has uniform lower eigenvalue c_J>0 by principal alias |b_M(p/M)|≥2/π on p∈[-π,π] (four powers, squared), while (B) with e=0 gives gradient energy ≤a^{k0}·8||v0||². Choose k0 large fixed so ratio≤κ/2. For v0 supported on a fixed finite deterministic coarse packet (or δ), the entire first k0 ancestor support has fixed finite radius/count independent UV cutoff. On event all actual local raw faces/noises on this support sufficiently small (conditional fixed hard/ordinary tail), choose consistent nested root gauges on this finite covering region; actual raw covariant transports are close to their flat phases by finite loop/Repair comparisons, and actual finite T product plus gradient close to flat in operator norm O_{L,k0,packet}(η), uniformly v0 in the fixed support. No toron on nonwrapping lifted support. Choose η sufficiently small. Thus norm≥c_J/2||v0||² and relative gradient≤κ after k0, then segmented bootstrap. This yields lower Gram on fixed finite supported high-start input subspace, up to subexp loss, by uniform scalar path bad-mass bound over each starting root in that fixed packet (finite union). It still does not prove arbitrary growing global low subspace or many low-precision stages preceding high start. U13 independently confirmed exact start-mass budget and this initialization alternative. No score.
