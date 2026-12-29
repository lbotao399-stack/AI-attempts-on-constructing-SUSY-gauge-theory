import XuGap.ActualCommonRNSpectralSummable
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open Set MeasureTheory Filter Topology
namespace XuGap
/-- A single subsequence with summable true squared H errors for all
countably many roster vectors; no individual fiber-specific subsequence. -/
theorem actualRNCommonSquareSubsequence {H:Type} [NormedAddCommGroup H]
    (v:ℕ→ℕ→H) (hv:∀ i,Tendsto (fun n=>v n i) atTop (𝓝 0)):
    ∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧∀ i,Summable (fun n=>‖v (σ n) i‖^2):=by
  have h (n i:ℕ):∀ᶠ m in atTop,‖v m i‖^2≤(1/2:ℝ)^n:=by
    have hlim:Tendsto (fun m=>‖v m i‖^2) atTop (𝓝 0):=by
      simpa using ((hv i).norm.pow 2)
    have he:=hlim.eventually (gt_mem_nhds (pow_pos (by norm_num:0<(1/2:ℝ)) n))
    exact he.mono fun m hm=>hm.le
  choose b hb using (fun n i=>eventually_atTop.1 (h n i))
  let σ:=fun n=>max n ((Finset.range (n+1)).sup (b n))
  refine ⟨σ,?_,?_⟩
  · exact tendsto_atTop_mono (fun n=>le_max_left _ _) tendsto_id
  · intro i
    apply (summable_nat_add_iff i).1
    apply Summable.of_nonneg_of_le (fun n=>sq_nonneg _) _ (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num))
    intro n
    have hi:i∈Finset.range (n+i+1):=Finset.mem_range.mpr (by omega)
    have hbi:b (n+i) i≤σ (n+i):=
      (Finset.le_sup (f:=b (n+i)) hi).trans (le_max_right _ _)
    refine (hb (n+i) i _ hbi).trans ?_
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num))

#print axioms XuGap.actualRNCommonSquareSubsequence
end XuGap
