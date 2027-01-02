import HiddenPrice
import Paper.Vary

/-! # The single-link comparison is available for every fixed smooth cutoff -/

namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {t : ℝ} {w : SU2 → ℝ}

theorem hidden_radius (ht : 0 ≤ t) (hu : 3*t ≤ 2) : ∃ g : SU2, size g = 3*t := by
  have h : Continuous (fun x => size (arc 0 x)) :=
    ((continuous_subtype_val.comp (arc_continuous 0)).sub continuous_const).norm
  have h0 : size (arc 0 0) = 0 := by simp [arc_zero,size]
  have hπ : size (arc 0 Real.pi) = 2 := by
    have e : (arc 0 Real.pi).val = -1 := by simp [arc]
    have he := size_trace (arc 0 Real.pi)
    rw [show (Matrix.trace (arc 0 Real.pi).val).re = -2 by rw [e]; norm_num] at he
    norm_num only [sub_neg_eq_add,show (2:ℝ)+2 = 4 by norm_num,abs_of_pos (by norm_num : (0:ℝ)<4)] at he
    have hp : 0 ≤ size (arc 0 Real.pi) := norm_nonneg _
    unfold size at *
    nlinarith
  have hi := intermediate_value_Icc Real.pi_pos.le h.continuousOn
  obtain ⟨x,_,hx⟩ := hi (show 3*t ∈ Set.Icc (size (arc 0 0)) (size (arc 0 Real.pi)) by
    rw [h0,hπ]; exact ⟨by positivity,hu⟩)
  exact ⟨arc 0 x,hx⟩

theorem hidden_cutoff (hw : IsCutoff w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≤ δ → 3*t ≤ 2 ∧
      ∀ g, size g ≤ 4*t → w 1/2 ≤ w g ∧ w g ≤ 2*w 1 := by
  obtain ⟨ε,he,h⟩ := Metric.continuousAt_iff.mp (hw.continuous.continuousAt (x:=1))
    (w 1/2) (half_pos hw.one)
  refine ⟨min (ε/8) (1/2),by positivity,fun t ht => ⟨?_,fun g hg => ?_⟩⟩
  · linarith only [(le_min_iff.mp ht).2]
  · have hd : dist g 1 = size g := by rw [Subtype.dist_eq,dist_eq_norm]; rfl
    have hp := h (show dist g 1 < ε by rw [hd]; linarith only [he,hg,(le_min_iff.mp ht).1])
    rw [Real.dist_eq,abs_lt] at hp
    constructor <;> linarith only [hp.1,hp.2,hw.one]

end
end Paper.Occupied
