import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic

/-! Assemble the genuine fixed finite parameter bank by its entries.
The Pi sup norm does not introduce a cardinal factor. All entries
still appear in the true bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativeFinitePiJetCap432
    {E F I:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F][Fintype I]
    (f:E→I→F)(k:ℕ)(x:E)(C:ℝ)(hC:0≤C)
    (hf:ContDiff ℝ k f)
    (h:∀i,‖iteratedFDeriv ℝ k (fun a=>f a i) x‖≤C):
    ‖iteratedFDeriv ℝ k f x‖≤C:=by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let P:(I→F)→L[ℝ]F:=ContinuousLinearMap.proj i
  have hp:P∘f=(fun a=>f a i):=rfl
  have he:=P.iteratedFDeriv_comp_left hf.contDiffAt (x:=x) (i:=k) le_rfl
  rw [hp] at he
  change ‖(iteratedFDeriv ℝ k f x v) i‖≤_
  have hc:iteratedFDeriv ℝ k (fun a=>f a i) x v=(iteratedFDeriv ℝ k f x v) i:=by
    rw [he]
    rfl
  rw [←hc]
  exact ((iteratedFDeriv ℝ k (fun a=>f a i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h i) (by positivity))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFinitePiJetCap432
