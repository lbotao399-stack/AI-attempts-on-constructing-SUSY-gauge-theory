import XuGap.MeasureSum

/-! Independent pinned Lean4.19 trust-zero replay EXIT0, no warnings, both declarations only allowed logic axioms Dec28. Direct positive-average route to the measurement shell summation.
Unlike CenteredBand.sum this does not require a cyclic local field
record in the limiting representation. The actual vanishing lowpass
tail is supplied by the original positive-average proof, separately. -/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Momentum → H →L[ℂ] H} {e C q : ℝ}

theorem TransferBand.sum_of_zero_tail (S : TransferBand e A)
    (he : 0 < e) (hq : 0 < q)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ e →
      ‖shellRead centerRing.test τ A‖ ≤ C*(τ/e)^q)
    (ht : Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer e j) A)
      atTop (𝓝 0)) :
    ‖A 0‖ ≤ C / (1 - (1/4:ℝ)^q) := by
  let U (j : ℕ) := shellRead centerTest.test (shrinkingTransfer e j) A
  have hh (j : ℕ) : dist (U j) (U (j+1)) ≤ C*((1/4:ℝ)^q)^j := by
    rw [dist_eq_norm]
    change ‖shellRead centerTest.test (shrinkingTransfer e j) A -
      shellRead centerTest.test (shrinkingTransfer e (j+1)) A‖ ≤ _
    rw [shrinkingTransfer_succ,S.step,← shrinkingTransfer_ratio he]
    exact h _ (shrinkingTransfer_pos he j)
      (mul_le_of_le_one_right he.le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hq' := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hq
  have hb := dist_le_of_le_geometric_of_tendsto _ _ hq' hh ht 0
  rw [dist_eq_norm,sub_zero] at hb
  change ‖shellRead centerTest.test (shrinkingTransfer e 0) A‖ ≤ _ at hb
  rw [show shrinkingTransfer e 0 = e by simp [shrinkingTransfer],S.plateau he,
    pow_zero,mul_one] at hb
  exact hb

variable {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D}
  {P : ℝ → H →L[ℂ] H} {K : ℝ}
  (w : WardCore S g) (p : EnergyCut (S.P 0) P) (R : ℝ) (hk : 0 ≤ K)

include w hk in
/-- The actual limiting local readings need only furnish their Ward
pair and an actually vanishing low transfer tail. No abstract cyclic
vacuum hypothesis is used in this shell estimate. -/
theorem measurement_smoothed_of_zero_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E r : ℝ} (he : 0 < E) (hr : 0 < r), r*E ≤ 1 →
      ∀ (A : Momentum → H →L[ℂ] H),
        RegularBand A → TransferBand (r*E) A →
        MeasurementOrbit g p he hr R K A →
        Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer (r*E) j) A)
          atTop (𝓝 0) →
        ‖A 0‖ ≤ C * (r*E) := by
  obtain ⟨C,hC⟩ := measurement_rings w p R hk
  let c := C / (1 - (1/4:ℝ)^((1:ℝ)/2))
  refine ⟨|c|,abs_nonneg _,?_⟩
  intro E r he hr hu A a b o ht
  have he' := mul_pos hr he
  have h := b.sum_of_zero_tail he' (q := (1:ℝ)/2) (by norm_num)
    (C := C * (r*E)) (fun τ hτ _ => by
      rw [← Real.sqrt_eq_rpow]
      exact hC he hr hu hτ A a b o) ht
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self c) he'.le))
  unfold c
  rw [div_mul_eq_mul_div]

#print axioms XuGap.TransferBand.sum_of_zero_tail
#print axioms XuGap.measurement_smoothed_of_zero_tail
end XuGap
