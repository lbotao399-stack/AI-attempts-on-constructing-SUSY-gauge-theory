import CoreMatch
import PriceExtend

/-! # The same coupling shift works for both comparisons -/
namespace Paper.Occupied
open ConnectedCutoff
open scoped ContDiff
noncomputable section

theorem price_matchedShift {w : SU2 → ℝ} {f : ℝ → ℝ} {d δ : ℝ}
    (hδ : 0 < δ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hf1 : _root_.deriv f 0 = 0)
    (hg : ∀ g : SU2, size g ^ 2 < δ → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    matchedShift w d := by
  let k := fun z : ℝ => Real.exp (f (2-z))
  have hk : ContDiff ℝ ∞ k := (hf.comp (contDiff_const.sub contDiff_id)).exp
  obtain ⟨C,r,hC,hr,H⟩ := core_log_remainder hk (Real.exp_pos _)
  have hd : _root_.deriv (fun z => f (2-z)) 2 = 0 := by
    have h := ((hf.differentiable (by simp)) (2-2)).hasDerivAt
    have h' := h.comp (2:ℝ) ((hasDerivAt_id' (2:ℝ)).const_sub 2)
    simpa only [Function.comp_def,sub_self,hf1,zero_mul] using h'.deriv
  refine ⟨C,min δ r,hC,lt_min hδ hr,fun g h => ?_⟩
  obtain ⟨hw,he⟩ := hg g (lt_min_iff.mp h).1
  refine ⟨hw,?_⟩
  have ht := (H (size g ^ 2) (sq_nonneg _) (lt_min_iff.mp h).2).2
  simp only [k,Real.log_exp,hd,zero_mul,add_zero,sub_self,hf0,sub_zero,sub_sub_cancel] at ht
  rw [← he,show size g ^ 4 = (size g ^ 2)^2 by ring]
  exact ht

end
end Paper.Occupied
