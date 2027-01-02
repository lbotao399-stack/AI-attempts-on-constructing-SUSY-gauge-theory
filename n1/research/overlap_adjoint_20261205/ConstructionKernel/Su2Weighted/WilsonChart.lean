import Su2Weighted.Links

/-! A common chart for the weighted Wilson matrices, independent of the number of varied links. -/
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

variable [NeZero n] {t : ℝ} {f : Site n → ℝ}

theorem hop_weighted_delta (Z W : Links n) (μ : Fin 4)
    (ht : 0 ≤ t) (hp : t ≤ 1/2) (hf : Slope t f) :
    ‖weight (slots f) (slots f) (hopLink Z μ) -
      weight (slots f) (slots f) (hopLink W μ)‖ ≤ 2 * ‖Z-W‖ := by
  let A := hopLink Z μ - hopLink W μ
  have he := one_row (slots f) (slots f) A (fun i => (advance i.1 μ,i.2)) (by
    intro i j hij
    by_cases hj : j.1 = advance i.1 μ
    · exact congrArg f hj
    exact (hij (by simp [A,hopLink,blockShift,advancePerm,hj])).elim)
    ht (by linarith) (fun i => hf i.1 μ)
  rw [← map_sub]
  change ‖weight (slots f) (slots f) A‖ ≤ _
  have ha : ‖A‖ ≤ ‖Z-W‖ := hop_delta _ _ _
  nlinarith [add_norm (weight (slots f) (slots f) A) A,norm_nonneg A]

theorem wilson_delta (Z W : Links n) (ht : 0 ≤ t) (hp : t ≤ 1/2) (hf : Slope t f) :
    ‖weight (slots f) (slots f) (wilson Z) - weight (slots f) (slots f) (wilson W)‖ ≤
      16*‖Z-W‖ := by
  rw [wilson,wilson,kernel_weight,kernel_weight]
  refine (kernel_change _ _ _ _ (fun μ => hop_weighted_delta Z W μ ht hp hf) ?_).trans_eq (by ring)
  intro μ
  rw [transpose,transpose,← Matrix.transpose_sub,transpose_norm]
  have hh := hop_weighted_delta Z W μ ht hp hf.neg
  rw [slots_neg] at hh
  exact hh

variable {U : Config n} {β : ℝ}

theorem wilson_ball (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (ht : 0 ≤ t) (hp : t ≤ 1/32768) (hf : Slope t f) {Z : Links n} (hz : ‖Z-actual U‖ ≤ 1/32768) :
    ‖weight (slots f) (slots f) (wilson Z) - wilsonH U‖ ≤ 16*(‖Z-actual U‖+t) ∧
    ‖weight (slots f) (slots f) (wilson Z)‖ ≤ 9 ∧
    ‖slack (weight (slots f) (slots f) (wilson Z))‖ ≤ 1023/1024 := by
  have hc := wilson_delta Z (actual U) ht (by linarith) hf
  rw [wilson_actual] at hc
  have hd := (norm_sub_le_norm_sub_add_norm_sub _ (weight (slots f) (slots f) (wilsonH U))
    (wilsonH U)).trans (add_le_add hc (wilson_change U ht (by linarith) hf))
  have hn : ‖wilsonH U‖ ≤ 8 := by nlinarith [bg_norm β U (as_background h)]
  refine ⟨hd.trans_eq (by ring),?_,perturbed_slack _ _ hn (sharp_slack h) (by linarith)⟩
  linarith [add_norm (weight (slots f) (slots f) (wilson Z)) (wilsonH U)]

theorem plain_ball (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    {Z : Links n} (hz : ‖Z-actual U‖ ≤ 1/32768) :
    ‖wilson Z‖ ≤ 9 ∧ ‖slack (wilson Z)‖ ≤ 1023/1024 := by
  have hw := (wilson_ball h (t:=0) (f:=0) (by norm_num) (by norm_num)
    (by intro x μ; simp) hz).2
  have he : weight (slots 0) (slots 0) (wilson Z) = wilson Z := by
    ext i j
    simp [entry,slots]
  rwa [he] at hw

end XuGap.Su2Construction.Weighted
end
