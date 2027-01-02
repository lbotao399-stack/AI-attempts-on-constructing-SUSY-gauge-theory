import Su2Weighted.MarkedDifference

/-! Complete one-link responses of the nonlinear Dirac matrix, averaging projection, lifted precision and lifted inverse on one common chart. -/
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

variable [NeZero n] {t M m β : ℝ} {U : Config n} {Z W : Links n} {f : Site n → ℝ}
  {e : Link n}

theorem dirac_response (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (he : Except e Z W)
    (hz : ‖Z-actual U‖ ≤ width M) (hw : ‖W-actual U‖ ≤ width M) :
    TraceBound (weight (slots f) (slots f) (dirac m (wilson Z)) -
      weight (slots f) (slots f) (dirac m (wilson W))) (15360000 * (1+M) * ‖Z-W‖) := by
  have hs := width_small (hm.trans hM)
  have ⟨_,h₁,h₂⟩ := wilson_ball h ht (hp.trans hs) hf (hz.trans hs)
  have ⟨_,h₃,h₄⟩ := wilson_ball h ht (hp.trans hs) hf (hw.trans hs)
  rw [dirac_weight _ _ _ (plain_ball h (hz.trans hs)).2,
    dirac_weight _ _ _ (plain_ball h (hw.trans hs)).2]
  apply (trace_dirac h₁ h₃ h₂ h₄ (trace_wilson he ht (by linarith) hf) m).mono
  have hc : |1-m| ≤ 1+M := by rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

variable {U : Config (n*3)} {Z W : Links (n*3)} {f : Site (n*3) → ℝ} {e : Link (n*3)}

theorem avg_response (h : 0 ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f)
    (he : Except e Z W) (hz : ‖Z-actual U‖ ≤ width M) (hw : ‖W-actual U‖ ≤ width M) :
    TraceBound (weight (slots f) (slots f) ((avg Z)ᵀ * avg Z) -
      weight (slots f) (slots f) ((avg W)ᵀ * avg W)) (196608 * ‖Z-W‖) := by
  have hs := width_small h
  have ha := link_small U (show ‖Z-actual U‖ ≤ 1 by linarith)
  have hb := link_small U (show ‖W-actual U‖ ≤ 1 by linarith)
  rw [compose _ (slots (coarse f)),compose _ (slots (coarse f))]
  apply (trace_product (trace_back he ha hb ht (by linarith) hf)
    (trace_avg he ha hb ht (by linarith) hf)).mono
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (avg_control h ht hp hf hz).1 (by positivity))
    (mul_le_mul_of_nonneg_right (avg_control h ht hp hf hw).2.1 (by positivity))).trans_eq (by ring)

theorem full_response (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (he : Except e Z W)
    (hz : ‖Z-actual U‖ ≤ width M) (hw : ‖W-actual U‖ ≤ width M) :
    TraceBound (weight (slots f) (slots f) (full m Z) -
      weight (slots f) (slots f) (full m W)) (16000000 * (1+M) * ‖Z-W‖) := by
  rw [full,full,map_add,map_add,add_sub_add_comm]
  apply ((dirac_response h hm hM ht hp hf he hz hw).add
    (avg_response (hm.trans hM) ht hp hf he hz hw)).mono
  linarith [mul_nonneg (hm.trans hM) (norm_nonneg (Z-W)),norm_nonneg (Z-W)]

theorem inverse_response (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (he : Except e Z W)
    (hz : ‖Z-actual U‖ ≤ width M) (hw : ‖W-actual U‖ ≤ width M) :
    TraceBound (weight (slots f) (slots f) (full m Z)⁻¹ -
      weight (slots f) (slots f) (full m W)⁻¹) (6400000000000000 * (1+M) * ‖Z-W‖) := by
  have ⟨h₁,h₂,_⟩ := chart_inverse h hm hM ht hp hf hz
  have ⟨h₃,h₄,_⟩ := chart_inverse h hm hM ht hp hf hw
  rw [inverse _ _ (chart_unit h hm hM hz)] at h₂ ⊢
  rw [inverse _ _ (chart_unit h hm hM hw)] at h₄ ⊢
  have hb := full_response h hm hM ht hp hf he hz hw
  apply (trace_inverse h₁ h₃ hb).mono
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h₂ hb.nonneg) h₄ (norm_nonneg _)
    (mul_nonneg (by norm_num) hb.nonneg)).trans_eq (by ring)

end XuGap.Su2Construction.Weighted
end
