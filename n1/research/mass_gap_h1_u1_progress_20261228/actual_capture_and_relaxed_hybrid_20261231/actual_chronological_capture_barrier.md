# Actual chronological B lower capture: exact one-step loss and sharp barrier of the available weak renewal

Use original Tangent §1 (blob 50e9ee7f6f6be6e8ea8f33d042fa987b5dd20228), Interval §§1–2 (813d57fed03586e065210e45446d9dc5c73369c2), Integrand §1 (2d7533f6e81eb64d8a9b608248764072445d4367). Fixed plateau ratio L, actual counting norms, actual sampled path transports including seam signs/root frame and the literal normalized auxiliary history. This is an exact one-step geometric conversion and identifies a missing lower-renewal estimate. It does not assert a lower capture probability.

## 1. Exact loss of the original unmodified average

At j+1→j original S_j=L^{3/2} E_α R_α, where α=(u',r',coordinate order) has actual positive normalized sampling law of Interval §2; (R_α ψ)_y=P_{y,α}ψ(Ly+u'+r'), with each P unitary actual adjoint/root-frame transport. For fixed u',order, uniform r' over the L⁴ centered digits tiles the fine sites once. Define M_j=L^{1/2}S_j=L² E_α R_α. Then
 E_α ||L²R_α ψ||²=||ψ||²,
 ||ψ||²−||M_j ψ||²=(1/2)E_{α,α'}||L²R_α ψ−L²R_{α'}ψ||².
Exact Hilbert variance, all draws (no comparison T, no perturbative mean).
If actual sampled fine links equal the links defining native covariant gradient on ψ over these paths (unrepaired good chart), both paths have length≤C_J L and end at same root; root frame cancels. Telescope each transported ψ difference along the concatenated paths, using only unitarity and covariant differences; each edge appears in bounded number of nearby coarse-root paths at fixed ratio. Thus exact uniform one-step upper loss ≤C_L ||∇_{U_{j+1}}ψ||². On repaired branch need explicitly add difference between compatible path links and the raw links for ψ; equality of path links is not automatic under repairs. More generally use gradient on literal compatible field for this loss, and pay repair residual separately.

For an exact raw/native packet ψ with ||∇ψ||₂≤C a_N and strict unrepaired chart, first step M_{N-1} acts as almost isometry, loss O_L(a_N²). Native D-low alone does not imply this kinetic cap; even granting it does not prove cumulative lower capture.

## 2. Exact coarse gradient comparison with held chronological mismatch

Let U' be the ACTUAL coarse links of this step, U the fine links used in the sampled paths. For y+μ use identical α (offsets and path order) as at y. Its fine site x'=x+L μ. Let T_{x',x} be literal straight fine parallel transport along L links, including seam on spin lift. Define Δ_{y,α,μ} to be difference of the two maps from the fine fiber at x to the coarse fiber at y (say U'(y,μ) transports y+μ→y):
 Δ=Ad U'(y,μ) P_{y+μ,α} T_{x',x}−P_{y,α}.
Each map unitary. Then
 [∇_{U'}M_j ψ](y,μ)=L² E_α {Ad U' P_{y+μ,α}(ψ(x')−T_{x',x}ψ(x)) + Δ ψ(x)}.
This is an algebraic identity, no assumed path compatibility. Jensen and actual digit tiling imply the first term's ℓ² norm over y,μ ≤L ||∇_U ψ||₂: sum_x each straight segment Cauchy gives L²∑ fine gradients. The second term admits exact norm bound by
 [L⁴ Σ_{y,μ} E_α ||Δ_{y,α,μ}ψ(x)||²]^{1/2}.
In particular if δ_j=sup_{y,α,μ}||Δ|| then ≤2δ_j||ψ||₂ in d=4. This is the true chronological mismatch, not just difference of coarse curvature norms. On a fully weak intact local chart all paths lie in fixed ratio hull; compare their closed loop by plaquette telescoping, and coarse Qr transport relative to a chosen fine representative path via original local weak comparison and noise. If those true paths/noise bounds are supplied, δ_j≤C_L (local fine weak radius+coarse additive rotation), generally first order O(t_j) not squared. No assertion of global all-weak chart or uniform lower probability. Original B1 only one-step weak quotient tangent with O(η) perturbation, no verified all-depth path compatibility.

## 3. Why existing upper contract cannot produce a lower bound

Normalize raw ψ_N and iterate ψ_j=M_j ψ_{j+1}, each M_j contraction by §1. Let g_j=||∇_{U_j}ψ_j||. Even assuming no repairs, fully weak charts and the favorable bound δ_j≤C_L t_j at every step, §2 only implies
 g_j≤L g_{j+1}+C_L t_j,
 g_j≤L^{N-j}g_N+C_L Σ_{k=j}^{N-1} L^{k-j}t_k.
At original fixed plateau t_k=β_k^-1/2 times slowly growing weak radius (x_k~k). With g_N=O(a_N), first term O(a_j) is good, but the second bound contains L^{N-1-j} t_{N-1} and grows exponentially for fixed j. Actual g_j trivially bounded by 4, so this is no information on small loss. Exact telescoping
 ||ψ_s||²=1−Σ_{j=s}^{N-1} (||ψ_{j+1}||²−||M_jψ_{j+1}||²)
requires summable *actual sampled variance relative to input norm* (or other lower renewal). An upper contraction ||M_j||≤1 and small initial native kinetic cannot eliminate the accumulating mismatch by themselves. No geometry counterexample to actual law claimed: this is a precise failure of the available deterministic inequality. Needed missing primitive is a chronological low-frame residual transport with cancellation of the coarse mismatch contributions (e.g. true covariant commutator whose longitudinal derivative is absorbed by frame and high-frequency part contracts) or probability control of sampled variance on adaptive native low packets. The original odd-mark coefficient recurrence of Carry integrates fixed actual measured source labels; it is NOT a pointwise gradient recurrence for a gauge-dependent native eigenspace. Cannot substitute an adaptive ψ into its contraction without an actual new source.

The wave factors in B=e^{Σ z_j/2} L^{-(N-s)/2} M_s...M_{N-1} are deterministic fitted scalar, with existing polynomial bounds, and do not repair zero/small singulars of M product. A true lower bound on normalized cumulative M restricted native P would yield physical B lower frame (up to known wave factors); raw one-step lower alone does not.
