import XuGap.ActualSpatialMotion
import XuGap.ActualFrequencyCut
import XuGap.ActualFrequencyShift
set_option maxHeartbeats 1000000
noncomputable section
open Set Metric Filter Topology
open scoped SchwartzMap
namespace XuGap

theorem actual_small_smul_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0<r) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, -δ<t → t<δ → ‖t • x‖≤r := by
  let δ := r/(1+‖x‖)
  refine ⟨δ,by dsimp [δ]; positivity,fun t ht1 ht2 => ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ δ*‖x‖ := mul_le_mul_of_nonneg_right (abs_lt.2 ⟨ht1,ht2⟩).le (norm_nonneg _)
    _ ≤ r := by
      dsimp [δ]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le

theorem actualScalar_spatialCenter_zero
    (L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ) (r : ℝ) (hr : 0<r)
    (hspace : ∀ g∈actualSpatialTests 0 (2*r), L g=0)
    (V : Submodule ℂ 𝓢(Momentum,ℂ))
    (hVshift : ∀ w g, g∈V → actualTestShift w g∈V)
    (hprop : ∀ (g : 𝓢(Momentum,ℂ)), g∈V → ∀ (w : Momentum) (δ : ℝ), 0<δ →
      (∀ t : ℝ, -δ<t → t<δ → L (actualTestShift (t • w) g)=0) →
      ∀ t : ℝ, L (actualTestShift (t • w) g)=0)
    (c : Momentum) (g : 𝓢(Momentum,ℂ)) (hgc : g∈actualSpatialTests c r) (hgV : g∈V) :
    L g=0 := by
  let g0 := actualTestShift (-c) g
  have hg0 := actualTestShift_space_center c r g hgc
  have hg0V : g0∈V := hVshift (-c) g hgV
  obtain ⟨δ,hδ,hsmall⟩ := actual_small_smul_radius (actualSpaceProjection c) hr
  have hz : ∀ t : ℝ, -δ<t → t<δ → L (actualTestShift (t • c) g0)=0 := by
    intro t ht1 ht2
    apply hspace
    apply actualTestShift_small_space g0 hg0
    rw [map_smul]
    exact hsmall t ht1 ht2
  have hh := hprop g0 hg0V c δ hδ hz 1
  rw [show (1:ℝ) • c=c from one_smul _ _,show g0=actualTestShift (-c) g from rfl,
    actualTestShift_add,add_neg_cancel,actualTestShift_zero] at hh
  exact hh


#print axioms XuGap.actual_small_smul_radius
#print axioms XuGap.actualScalar_spatialCenter_zero
end XuGap
