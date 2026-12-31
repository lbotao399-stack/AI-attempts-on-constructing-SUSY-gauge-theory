# Actual general weak SU(2) predictor: global cubic defect reduction, December 31

One fixed plateau L odd≥3, J fixed, complete actual original minimizing branch on all needed patches, literal physical fine U and deterministic minimizing Q (no noise). Assume all principal actual fine plaquette logs ||F_ij||∞≤η sufficiently small, fine torus larger than fixed patches. Uses B1 peer-accepted actual affine local cubic coefficient and constant commuting exact predictor, U13 peer-accepted improved discrete curvature commutator/Hodge inequality. This reduces the true global non-Abelian energy comparison to a sharp filtered covariant variance inequality; it does NOT yet prove that remaining inequality or all-depth contraction.

## 1. Local actual axial gauge compared to affine reference

For each coarse root r separately choose one enlarged fixed contractible axial tree box containing every required path/frame for all positive coarse orientations q based at r. Original actual covariance means these root-local gauges do not alter any energy outputs. Gauge links into axial path gauge. Each internal link equals actual root-loop holonomy, expressible by a fixed finite succession of elementary plaquette path exchanges/backtrack cancellations. Thus it is a product of boundedly many actual fine face holonomies, each transported to root along literal finite intermediate path. No arbitrary independent frames.

For each such transported actual F_p at its base x, compare with corresponding F_ij(r): telescoping along its own root-to-x transport path gives difference norm ≤ sum over fixed box of actual covariant nearest-neighbor differences |(T_k−1)F_ab| (reverse differences transported to neighboring site, same norm). Consequently the actual axial links differ from the products of the corresponding exp(±F_ij(r)) by at most C times this sum. Define reference affine fine links U_μ^aff(x)=exp(½ Σ_ν F_{νμ}(r)(x−r)_ν), on same box, and put them in SAME combinatorial axial tree gauge. Any finite word in exp(linear combinations of root F's) differs from exp(sum of those linear combinations) by at most C Σ_{ij,kl}|[F_ij(r),F_kl(r)]|: finite product Duhamel estimate for small bounded Lie algebra inputs (commutator form, no generic Oη² replacing it). In particular actual affine face holonomies transported to root equal exp(±F_ij(r)) up to this commutator bound, and their axial root loops obey the same comparison. The log map on this fixed identity chart is Lipschitz. Hence both sets of actual small axial link angles obey
 max_e|A_e|,max_e|A_e^aff|≤Cη,
 |A−A^aff|≤C D_r,
 D_r=Σ_{p,dir in enlarged box} |∇_dir F_p|+Σ_{ij,kl}|[F_ij(r),F_kl(r)]|.
The finite vector of local link angles may use Euclidean norm. Affine link angles ≤C M_r with M_r=max_{ij}|F_ij(r)|. After summing coarse roots, bounded patch overlap implies Σ_r D_r² ≤C||∇F||² by improved actual commutator-energy lemma Σ comm²≤Cη||∇F||². Likewise root commutator count alone ≤Cη||∇F||².

## 2. Exact local analytic defect with quadratic variance removed

For each q of orientation ij at r, define E_q average over actual z weighted by w=B_L^J and i,j offsets 0,…,L−1 uniformly (normalized Q2 row divided by L²). Take actual plaquette logs in the common root axial gauge (same fields, same transports). Let V_q=E_q||F_p^g||²−||E_q F_p^g||²≥0 actual Euclidean transported curvature variance. Define local scalar analytic function of the small raw angle vector
 R_r(A)=Σ_{q at r}[ L^-4 r(Q_q(A))²−E_q r(U_p(A))²+V_q(A)].
Here r in r(Q) is original chord function, root r is contextual. All actual good minimizing branches analytic on finite chart. At degree2 original linear curl d'Qr=Q2d makes normalized coarse term ||E_q dA||² and fine term E_q||dA||². Added variance cancels their difference exactly. Thus R_r has degree≥3 Taylor. It is invariant under simultaneous adjoint conjugation of all A variables. For su(2) adjoint = real 3-vector, any invariant scalar cubic is a finite sum of scalar triple products <A_i,[A_j,A_k]>: signed π rotations eliminate components other than distinct coordinate indices, proper coordinate rotations force alternation. Write R=P3+R_{≥4}.

Compare P3(A) to P3(A^aff). Each term in difference has one ΔA of size D_r and a bracket of two affine entries, or ≥2 ΔA entries with remaining sup Oη. Affine entries are linear combinations of root F with remainder O(comm(root)); hence their bracket bounded C comm(root). This yields
 |P3(A)−P3(A^aff)|≤C D_r comm(root)+Cη D_r²,
where comm(root)=Σ|[F_ij(r),F_kl(r)]|. Integrated over roots gives ≤C√η||∇F||² by actual commutator-energy lemma and CS.

For higher Taylor remainder analytic derivative at A^aff is O(M_r³), Hessian along actual-affine segment O(η²); hence
 |R_{≥4}(A)−R_{≥4}(A^aff)|≤C M_r³ D_r+Cη² D_r².

## 3. Actual affine remainder pays the potentially extensive pure curvature quartic

As a function of all root F orientations, f(F):=R_r(A^aff(F))−2σ² Σ_{i<j}<F_ij,K_ij>, K_ij=Σ_k[F_ik,F_kj], starts degree4 and is analytic invariant. Actual affine local coefficient independently proven B1: normalized local predicted energy minus actual normalized fine face energy has degree3 2σ²<F,K>; transported variance starts degree4 because all affine plaquette logs share the same leading F in each orientation. This holds in affine axial tree gauge too, whose transports are identity at degree0. No unknown quadratic frame coefficient used.

For commuting collinear root tuple F, affine links have exact constant commuting curvature; actual minimizing Q is exactly straight root transport, and transported variance zero (torus gauge). Hence
 f(F)=Σ_{ij}[L^-4 r(exp(L²F_ij))²−r(exp F_ij)²]≤−c Σ|F_ij|⁴
for small fixed η, because r(exp X)²=||X||²−c_0||X||⁴+O(||X||⁶) in SU2 (c_0>0) and L>1. This exact negative quartic baseline matters.

For arbitrary root F choose a largest vector v, norm M_r, project all other vectors to its line, producing F∥ retaining v. If M_r=0 no issue. Transverse displacement δ has ||δ||²≤C comm(root)²/M_r² from su(2) cross product. At collinear tuple, π rotation around v fixes F∥ and reverses all transverse δ, so first derivative of invariant f in δ vanishes exactly. Its Hessian is O(M_r²) on segment because f starts degree4 and all entries ≤M_r. Therefore f(F)≤−c M_r⁴+C comm(root)². Combine with previous higher-remainder difference via Young C M_r³ D_r≤(c/2)M_r⁴+C' M_r² D_r². No positive extensive η²||F||² remains.

Collecting local terms and summing roots gives
 Σ_r R_r(A_actual) ≤2σ² Σ_{r,ij}<F_ij(r),K_ij(r)>+C√η||∇F||².
All constants fixed L,J; no global gauge, each root separately. The commutator and derivative source is actual fine raw law geometry, not independent plaquette values.

## 4. True global energy and root-to-fine cubic pairing

Multiply by L⁴. Actual row counting of original centered box/area Q2 gives L⁴ Σ_{q} E_q r(U_p)² = Σ_{fine p} r(U_p)² exactly (positive physical row, each fine face total weight L^-4); define V=L⁴Σ_q V_q.

Replace L⁴ Σ_r H(F(r)) by Σ_x H(F(x)), H=Σ_{ij}<F_ij,K_ij>. Partition fine sites by actual centered blocks. Transport all F(x) to its block root along fixed finite path; scalar H invariant. Difference of triple pairings from root tuple bounded C D_block comm(root)+Cη D_block² by same cubic expansion as above, D_block sum actual curvature differences along block paths. Bounded overlap and commutator lemma sum ≤C√η||∇F||². Thus the actual total energy comparison is
 Σ_{coarse q} r(Q_q)²−Σ_{fine p}r(U_p)²
 ≤−V+2σ² Σ_{fine x,ij}<F_ij,K_ij>+C√η||∇_A F||².
By improved exact discrete Hodge identity, RHS ≤
 −V+(σ²+C√η)||∇_A F||²−σ²||d_A*F||²−σ²||d_AF||².
All terms use same actual raw U. This removes the previously harmonic extensive η² energy remainder in genuine non-Abelian global nonlinear predictor comparison. It is NOT yet ≤0: the sharp coefficient relating actual transported V to derivative energy is unpaid.

## 5. Remaining sharp filtered variance, not a claim

At flat small momenta centered convolution variance has σ² times derivative coefficient (plus area), consistent with smooth continuum total dissipative result. At high momenta a variance ≤full norm cannot dominate σ² times all raw derivatives uniformly for large L,J. Need apply the cubic pairing/Hodge comparison to an appropriately covariantly filtered curvature (replace cubic by filter at comm×variance cost), and show exact near-sharp filtered derivative bound by actual V. Raw plaquette vs transported filter commutators, true root sampling/alias, and all actual path weights must be paid; no such proof here. Failed patches, noise, physical stochastic tilted normalization and score still separate. Parent and B1 notified; seek independent peer.