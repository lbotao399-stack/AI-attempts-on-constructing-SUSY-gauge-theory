import Step05ActualNativeLocalLinearJetNormAt432

/-! A genuine normalized mixed derivative uses independent numbered
actual tangent directions, preserving each external scale tτ(e).
The operator-norm cap multiplies the true direction norms; any
absent local occurrence makes the corresponding slot zero. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Topology
open Filter
variable {E F G:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup F][NormedSpace ℝ F]
  [NormedAddCommGroup G][NormedSpace ℝ G]

theorem rawTopNativeMarkedJetPrice432(f:E→F)(x:E)(k:ℕ)(B:ℝ)(hB:0≤B)
    (hJet:‖iteratedFDeriv ℝ k f x‖≤B)(v:Fin k→E)(τ:Fin k→ℝ)(hτ:∀j,‖v j‖≤τ j):
    ‖iteratedFDeriv ℝ k f x v‖≤B*∏j:Fin k,τ j:=by
  refine ((iteratedFDeriv ℝ k f x).le_opNorm v).trans ?_
  have hp:(∏j:Fin k,‖v j‖)≤∏j:Fin k,τ j:=
    Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hτ j)
  exact mul_le_mul hJet hp (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) hB

theorem rawTopNativeMarkedLocalJetAbsent432(P:E→L[ℝ]G)(g:G→F)(f:E→F)(x:E)(k:ℕ)
    (hg:ContDiffAt ℝ k g (P x))(hSame:f=ᶠ[𝓝 x] (g∘P))(v:Fin k→E)(j:Fin k)(hj:P (v j)=0):
    iteratedFDeriv ℝ k f x v=0:=by
  rw [(hSame.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds,rawTopNativeLocalLinearJetPullbackAt432 P g x k hg]
  change iteratedFDeriv ℝ k g (P x) (fun i=>P (v i))=0
  exact ContinuousMultilinearMap.map_coord_zero _ j hj

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMarkedJetPrice432
#print axioms Step17Source.Occupied.Marked.rawTopNativeMarkedLocalJetAbsent432
