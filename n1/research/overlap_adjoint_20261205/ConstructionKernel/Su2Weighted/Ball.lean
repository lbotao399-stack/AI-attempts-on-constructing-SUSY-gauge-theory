import Su2Weighted.AverageChart

/-! Same positive radius for the exponential weights and all complex adjoint link variations, uniformly through zero mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def width (M : ℝ) : ℝ := 1 / (100000000000*(1+M))

theorem width_pos {M : ℝ} (h : 0 ≤ M) : 0 < width M := by unfold width; positivity

theorem width_small {M : ℝ} (h : 0 ≤ M) : width M ≤ 1/32768 := by
  unfold width
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem width_mass {M : ℝ} (h : 0 ≤ M) : (1+M) * width M = 1/100000000000 := by
  unfold width
  have he : 1+M ≠ 0 := by positivity
  field_simp
  ring

variable [NeZero n] {t M m β : ℝ} {U : Config (n*3)} {f : Site (n*3) → ℝ}
  {Z : Links (n*3)}

def full (m : ℝ) (Z : Links (n*3)) : Op (n*3) :=
  dirac m (wilson Z) + (avg Z)ᵀ * avg Z

theorem full_actual (U : Config (n*3)) (m : ℝ) : full m (actual U) = lifted U m := by
  rw [full,avg_actual,wilson_actual,actual_dirac,← average_transpose,Fine.lifted]

theorem avg_ball (h : 0 ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f)
    (hz : ‖Z-actual U‖ ≤ width M) :
    ‖weight (slots (coarse f)) (slots f) (avg Z) - average U‖ ≤ 4112 * width M ∧
    ‖weight (slots f) (slots (coarse f)) (avg Z)ᵀ - (average U)ᴴ‖ ≤ 4112 * width M := by
  have hs := width_small h
  have ha := link_small U (show ‖Z-actual U‖ ≤ 1 by linarith)
  have hb : ∀ e, ‖actual U e‖ ≤ 2 := fun e => by rw [link_norm]; norm_num
  have hq := front_delta ha hb ht (by linarith) hf
  have hr := back_delta ha hb ht (by linarith) hf
  rw [avg_actual] at hq
  rw [avg_actual,← average_transpose] at hr
  constructor
  · apply (norm_sub_le_norm_sub_add_norm_sub _
      (weight (slots (coarse f)) (slots f) (average U)) _).trans
    linarith [front_change U ht (by linarith) hf]
  apply (norm_sub_le_norm_sub_add_norm_sub _
      (weight (slots f) (slots (coarse f)) (average U)ᴴ) _).trans
  linarith [back_change U ht (by linarith) hf]

theorem avg_control (h : 0 ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f)
    (hz : ‖Z-actual U‖ ≤ width M) :
    ‖weight (slots (coarse f)) (slots f) (avg Z)‖ ≤ 2 ∧
    ‖weight (slots f) (slots (coarse f)) (avg Z)ᵀ‖ ≤ 2 ∧
    ‖weight (slots f) (slots f) ((avg Z)ᵀ * avg Z) - (average U)ᴴ * average U‖ ≤ 12336 * width M := by
  obtain ⟨hq,hr⟩ := avg_ball h ht hp hf hz
  have hs := width_small h
  have hl : ‖weight (slots (coarse f)) (slots f) (avg Z)‖ ≤ 2 := by
    linarith [add_norm (weight (slots (coarse f)) (slots f) (avg Z)) (average U),unit_average U]
  refine ⟨hl,?_,?_⟩
  · have hh := add_norm (weight (slots f) (slots (coarse f)) (avg Z)ᵀ) (average U)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose,unit_average] at hh
    linarith
  rw [compose _ (slots (coarse f))]
  apply (product_change _ _ _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,unit_average,one_mul]
  exact (add_le_add (mul_le_mul hr hl (norm_nonneg _)
    (by have := width_pos h; positivity)) hq).trans_eq (by ring)

end XuGap.Su2Construction.Weighted
end
