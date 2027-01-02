import Su2Weighted.Ball

/-! Uniform invertibility in the entire all-link ball, including both the massless endpoint and the simultaneous exponential conjugation. -/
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

variable [NeZero n] {t M m β : ℝ} {U : Config (n*3)} {f : Site (n*3) → ℝ}
  {Z : Links (n*3)}

theorem chart_change (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (hz : ‖Z-actual U‖ ≤ width M) :
    ‖weight (slots f) (slots f) (full m Z) - lifted U m‖ ≤ 1/20000 := by
  have hs := width_small (hm.trans hM)
  have hn : ‖wilsonH U‖ ≤ 8 := by nlinarith [bg_norm β U (as_background h)]
  have hw := (wilson_ball h ht (hp.trans hs) hf (hz.trans hs)).1
  have hd := dirac_change _ _ hn (sharp_slack h) (by linarith :
    ‖weight (slots f) (slots f) (wilson Z) - wilsonH U‖ ≤ 1/1024) m
  have hc : |1-m| ≤ 1+M := by rw [abs_le]; constructor <;> linarith
  have hδ := hd.trans (mul_le_mul hc
    (show 32800 * ‖weight (slots f) (slots f) (wilson Z) - wilsonH U‖ ≤
      1049600 * width M by linarith) (by positivity) (by linarith))
  rw [full,Fine.lifted,map_add,dirac_weight _ _ _ (plain_ball h (hz.trans hs)).2,
    ← actual_dirac,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hδ (avg_control (hm.trans hM) ht hp hf hz).2.2).trans ?_)
  have hh := width_mass (hm.trans hM)
  linarith [mul_nonneg (hm.trans hM) (width_pos (hm.trans hM)).le]

theorem chart_unit (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hz : ‖Z-actual U‖ ≤ width M) : IsUnit (full m Z) := by
  have hh := chart_change h hm hM (t:=0) (f:=0) le_rfl (width_pos (hm.trans hM)).le
    (by intro x μ; simp) hz
  have he : weight (slots 0) (slots 0) (full m Z) = full m Z := by
    ext i j
    simp [entry,slots]
  rw [he] at hh
  exact (near_lift h hm _ hh).1

theorem chart_inverse (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (hz : ‖Z-actual U‖ ≤ width M) :
    IsUnit (weight (slots f) (slots f) (full m Z)) ∧
    ‖weight (slots f) (slots f) (full m Z)⁻¹‖ ≤ 20000 ∧
    ‖weight (slots f) (slots f) (charge * full m Z)⁻¹‖ ≤ 20000 := by
  have ha := chart_unit h hm hM hz
  have hh := near_lift h hm _ (chart_change h hm hM ht hp hf hz)
  refine ⟨hh.1,?_,?_⟩
  · rw [inverse _ _ ha]
    exact hh.2.2.1
  have hc : IsUnit (charge (n:=n*3)) :=
    ⟨⟨_,star charge,Matrix.mul_eq_one_comm.mp charge_isometry,charge_isometry⟩,rfl⟩
  rw [inverse _ _ (hc.mul ha),compose _ (slots f),charge,spin]
  exact (charged_inverse _ hh.1).2.trans hh.2.2.1

end XuGap.Su2Construction.Weighted
end
