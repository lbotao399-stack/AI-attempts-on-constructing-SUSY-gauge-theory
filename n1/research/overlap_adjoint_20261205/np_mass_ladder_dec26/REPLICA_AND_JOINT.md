# Three-replica determinant exchange and joint toron-auxiliary transport
Finite 4^4 overlap, same beta=6 augmented gauge collar, all-axis AP fermions, periodic gauge fields. Research-only transient diagnostics, no continuum/physical coefficient/score or stationary precision claim.

## 1. Exchange

At fixed m_i>0, joint replica target is product_i [G(U_i,V_i) Pf(CD_mi(U_i))]. Let ℓ_i(x)=log Pf(CD_mi(x)). Swapping x_i,x_j preserves product Haar, leaves G factors exactly unchanged, and symmetric pair selection requires accept min(1, exp[ℓ_i(x_j)+ℓ_j(x_i)−ℓ_i(x_i)−ℓ_j(x_j)]). Dense actual overlap spectra permit simultaneous ℓ at .2,.4,.8; no stochastic estimates. Full six-permutation heatbath is also exact: conditional unordered triple of states, probability assignment π proportional to exp[Σ_i ℓ_i(x_π(i))]. Thus it preserves product measure and requires no further acceptance. Composing this with the individual reversible gauge-only block plus determinant MH preserves joint target in exact arithmetic; finite floats not interval-certified. Each local block uses fixed pre-specified random-scan kernel .02 collective proposal mixture, .1 full angle range, 800 steps. Seeds and initial states are fixed, not stationary.

Command:
    python -B replica_exchange.py --passes 1 --steps 800 --swaps 16 --threads 2 >exchange_774821.jsonl

Initial tags: 0=ladder_36102 last; 1=ladder_91304 last; 2=ladder_36104 initial. 16 adjacent random-scan swaps, one exact-enumeration assignment heatbath, one local block per mass, then 16 more swaps. 37 logged states, including repeats (not independent). Independent six-assignment transition matrix checks: weights .08256–.26436; detailed-balance defect 1.11e−15; stationarity defect2.06e−15. This validates scalar exchange arithmetic for fixed states, not gauge mixing.

25/32 swap accepts: .2↔.4 17/23, .4↔.8 8/9. All 3 whole local determinant blocks accepted. Collective gauge-only provisional accepts 6/9,8/15,11/18 respectively. Tag 0 has three and tag 1 two complete .2→.8→.2 label round trips, tag2 zero. Within-tag adjoint spans differ strongly from apparent slot spans:
- tag0 [.07473,.00295,.00354,.00603]
- tag1 [.10282,.00114,.04427,.00270]
- tag2 [.05847,.00075,.00065,.00689]
- each mass slot, across swaps, [.20606,.45780,1.27855,1.29999].

The large slot excursions reflect exchanged *existing* gauge neighborhoods, not spontaneous physical holonomy round trips. The within-tag trajectory is still short and poorly mixed. Replica exchange can improve transport between bridge masses, but by itself does not address gauge-only bottleneck. Archive retains all exact numeric arrays and tags, seed, masses, shape and beta.

## 2. Joint proposal for gauge auxiliary V

Existing distributed U collective step uses angle θ symmetric under sign, and construction axes/transports depend on unmodified transverse U links only; inverse uses -θ. In previous kernel, V_p fixed: support and acceptance penalize changed plaquettes P'_p against old V_p. Improve proposal by transporting V half-way. Define
    Q_p=P'_p P_p^†, R_p=(Q_p)^(1/2) principal SU2 square root, V'_p=R_p V_p.
For Q≠−I, R=(Q+I)/sqrt(2(1+tr(Q)/2)). Reverse ratio Q'=P P'^†=Q† gives R'=R†, hence V'=R V is exactly invertible. Reject branch ambiguity symmetrically. U transformation depends on U and proposal angle alone, preserving Haar conditional on unchanged links. Conditional V transformation is independent left Haar rotation on each plaquette, so joint U,V proposal has product Haar Jacobian one (triangular disintegration, no differentiability required). Covariance under site gauge action holds because Q and R conjugate at plaque base; V' conjugates accordingly. Symmetric angle law, gauge-only MH using full original G(U',V')/G(U,V) gives detailed balance. Fixed mixture powers reversible, outer determinant correction unchanged. In actual supported valid forward/reverse states P,P' near I; branch ambiguity impossible by support bound. This proposal moves V and P jointly but does NOT change target G.

Twelve actual gauge-scrambled fixtures: V covariance8.89e−16, V inverse1.33e−15, U inverse3.51e−16, density log covariance5.91e−12. No rigorous floating bound. Paired fixed-start independent proposal comparison on exact archived states and same θ/μ/u; both methods evaluate respective true gauge target log densities. This assesses one-step proposal performance, not chains or stationary acceptance:
| archive last | full angle range | fixed-V accept/64 | joint accept/64 |
|---|---:|---:|---:|
|36102|.1|45|52|
|36102|.25|17|27|
|36102|.5|20|35|
|91304|.1|38|56|
|91304|.25|28|36|
|91304|.5|8|17|
All 384 joint proposals had finite support; fixed-V 383. At .25 second start one fixed-only accept, so improvement is empirical, not pointwise mathematical dominance. Across both, 156/384 fixed vs223/384 joint. Per-proposal angle, direction, random log u, log G ratios recorded. No determinant correction in this paired *gauge-only* probe, since proposed gauge transitions are not actual chain states; actual determinant-corrected run documented separately.

## 3. Actual joint determinant-corrected block
    python -B joint_toron_run.py >joint_toron_run.jsonl
Seed812946, starting previous 91304 last, m=.4, 1600 gauge-only trials, toron prob .02 and fixed signed full angle .25. 12/25 collective provisional accept (12/22 aligned distributed, 0/3 isotropic fallback), 1/1 outer deterministic spectral MH accepts (log ratio .0076582). Actual adjoint holonomy vector moves [.740476,.541884,-.290129,-.329312]→[.840334,.367478,-.169611,-.330137], i.e. within-tag displacement [.099858,-.174407,.120518,-.000825]. H gap1.018636, actual A_min .145116, index0, log Pf0/Pf.4=-14.21071; 26.57s. No equilibrium inference and no controlled comparison of whole-block accepted transitions against fixed-V on identical random gauge paths. This is a concrete executed proof-of-mechanism for the joint move within actual determinant-corrected target.

All source archives (prior 12 checked and both new archives) load via allow_pickle=False, every member dtype non-object; zip CRCs validated. No hidden pickle or object loader.

## Lossless archived trajectory

The full dense NPZ repeats the same U, Vaux and spectral arrays during exchanges. `exchange_774821_packed.npz` stores six unique exact triples and an integer `ids` map of shape (37,3), plus all original tags/metadata. `pack_exchange.py` independently reconstructs all original arrays and compares dtype, shape and every byte. The packed file is equivalent data (111 state instances including repeats), SHA256 `5607078ba2e96482c370b012b56c4040dc695acc66d391ea8abda20ec31736f5`. CRC validated and `allow_pickle=False` loads every entry. To restore the original arrays: `z=np.load("exchange_774821_packed.npz",allow_pickle=False); arrays={k:z[k][z["ids"]] for k in ("U","Vaux","Aev")}`; add the metadata arrays with their original names. No compression of floating accuracy or time ordering.
