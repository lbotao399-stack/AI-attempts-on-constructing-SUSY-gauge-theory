import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic

/-! Ordered product type (not multiplicative field) inherits the
maximum of the two actual jet bounds, with no cardinal inflation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped ContDiff BigOperators

theorem rawTopNativeLocalProdJetCap432{E F G:Type}
    [NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F][NormedAddCommGroup G][NormedSpace ℝ G]
    (f:E→F)(g:E→G)(x:E)(k:ℕ)(B:ℝ)(hB:0≤B)
    (hf:ContDiffAt ℝ k f x)(hg:ContDiffAt ℝ k g x)
    (hF:‖iteratedFDeriv ℝ k f x‖≤B)(hG:‖iteratedFDeriv ℝ k g x‖≤B):
    ‖iteratedFDeriv ℝ k (fun a=>(f a,g a)) x‖≤B:=by
  rw [iteratedFDeriv_prodMk hf hg le_rfl]
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  change max ‖iteratedFDeriv ℝ k f x v‖ ‖iteratedFDeriv ℝ k g x v‖≤_
  apply max_le
  · exact ((iteratedFDeriv ℝ k f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hF (by positivity))
  · exact ((iteratedFDeriv ℝ k g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hG (by positivity))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalProdJetCap432
