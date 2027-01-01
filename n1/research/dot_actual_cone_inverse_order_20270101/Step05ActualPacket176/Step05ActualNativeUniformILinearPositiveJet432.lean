import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped ContDiff Topology
theorem rawTopNativeLinearMapPositiveJetCap432 {E G:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup G][NormedSpace ℝ G](P:E→L[ℝ]G)(x:E)(k:ℕ)(hk:1≤k):
    ‖iteratedFDeriv ℝ k P x‖≤‖P‖:=by
  let j:=k-1
  have hj:j+1=k:=by omega
  rw [←hj,←norm_iteratedFDeriv_fderiv]
  have he:fderiv ℝ (P:E→G)=(fun _ : E=>P):=by funext x;exact P.fderiv
  rw [he]
  by_cases h:j=0
  · rw [h,norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h]
    simp


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLinearMapPositiveJetCap432
