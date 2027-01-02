import Su2Weighted.Polar

/-! Weighted conjugation commutes with the full series, also away from zero mass. -/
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

variable [NeZero n]

def dirac (m : ℝ) (H : Op n) : Op n :=
  (m:ℂ) • 1 + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (1 + chir * polarity H))

theorem actual_dirac (U : Config n) (m : ℝ) : dirac m (wilsonH U) = massive U m := rfl

theorem dirac_weight (f : Site n → ℝ) (m : ℝ) (H : Op n) (hs : ‖slack H‖ ≤ 1023/1024) :
    weight (slots f) (slots f) (dirac m H) =
      dirac m (weight (slots f) (slots f) H) := by
  simp only [dirac,chir,map_add,map_smul,identity,compose (slots f) (slots f) (slots f),
    spin,polarity_weight _ H hs]

theorem dirac_change (P H : Op n) (hn : ‖H‖ ≤ 8) (hs : ‖slack H‖ ≤ 511/512)
    (hd : ‖P-H‖ ≤ 1/1024) (m : ℝ) :
    ‖dirac m P - dirac m H‖ ≤ |1-m| * (32800 * ‖P-H‖) := by
  rw [dirac,dirac,add_sub_add_left_eq_sub,← smul_sub,← smul_sub,
    add_sub_add_left_eq_sub,← mul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    norm_smul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [grading_norm,one_mul]
  linarith [polarity_change P H hn hs hd]

theorem weighted_massive {β : ℝ} {U : Config n}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) {f : Site n → ℝ} {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1/16384) (hf : Slope t f) :
    ‖weight (slots f) (slots f) (massive U m) - massive U m‖ ≤ |1-m| * (524800*t) := by
  have hw := wilson_change U h₀ (by linarith) hf
  have hs := sharp_slack h
  have hn : ‖wilsonH U‖ ≤ 8 := by nlinarith [bg_norm β U (as_background h)]
  rw [← actual_dirac,dirac_weight _ _ _ (by linarith)]
  apply (dirac_change _ _ hn hs (by linarith) m).trans
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

end XuGap.Su2Construction.Weighted
end
