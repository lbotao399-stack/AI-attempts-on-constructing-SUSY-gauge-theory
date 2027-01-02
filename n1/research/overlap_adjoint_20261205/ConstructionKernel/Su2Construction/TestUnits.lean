import Su2Construction.TestBound
import XuGap.EquationUnits

/-! Field units are factors in the rows. The measure is unchanged. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {m : ℝ}

theorem slot_length {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    len (Pi.single i (1 : ℂ)) = 1 := by
  have h := len_sq (Pi.single i (1 : ℂ))
  rw [Finset.sum_eq_single i] at h
  · simp at h
    exact h.resolve_right (by have := len_nonneg (Pi.single i (1 : ℂ)); linarith)
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem physical_cell (r : FixedRegulator) (f : r.slots → ℂ) :
    r.physicalFieldRow f =
      ((r.spacing : ℂ)^4) • (((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • f) := by
  rw [smeared_vector,smul_smul,← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_mul]
  have h := r.spacing_pos
  have hs : r.spacing ^ 2 * Real.sqrt r.spacing =
      r.spacing ^ 4 * (r.spacing * Real.sqrt r.spacing)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (by positivity)]
    linear_combination r.spacing^3 * Real.sq_sqrt h.le
  rw [hs]

theorem physical_length (r : FixedRegulator) (f : r.slots → ℂ) :
    len (r.physicalFieldRow f) =
      Real.sqrt r.spacing * Real.sqrt (r.spacing ^ 4 * ∑ i, ‖f i‖ ^ 2) := by
  rw [smeared_vector,len_smul,Complex.norm_of_nonneg (mul_nonneg
    (sq_nonneg _) (Real.sqrt_nonneg _)),← len_sq,
    show r.spacing ^ 4 = (r.spacing ^ 2) ^ 2 by ring,
    ← mul_pow,Real.sqrt_sq (mul_nonneg (sq_nonneg _) (len_nonneg _))]
  ring

theorem fixed_word (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (f : Fin k → r.slots → ℂ)
    {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
    ‖testIntegral r m (insertion r c (fun _ => f)) S‖ ≤
      C * (Real.sqrt μ⁻¹)^k * ∏ i, len (f i) := by
  have h := Presentation.word (r := r) (μ := μ) c (fun _ => f) C (fun j => len (f j))
    hc measurable_const hC (fun _ => len_nonneg _) bc (fun _ _ _ => le_rfl)
  refine (test_total hp ht hm S ⟨_,h⟩).2.2.trans ((presentation_bounds h).trans_eq ?_)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

theorem physical_sites (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (x : Fin k → r.slots)
    {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
    ‖testIntegral r m (insertion r c (fun _ j =>
      ((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • (Pi.single (x j) 1 : r.slots → ℂ))) S‖ ≤
      C * (Real.sqrt μ⁻¹)^k * ((r.spacing * Real.sqrt r.spacing)⁻¹)^k := by
  have hs := r.spacing_pos
  simpa only [len_smul,norm_inv,Complex.norm_of_nonneg (show 0 ≤ r.spacing *
    Real.sqrt r.spacing by positivity),slot_length,mul_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] using fixed_word hp ht hm S c
      (fun j => ((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • (Pi.single (x j) 1 : r.slots → ℂ)) hc hC bc

theorem physical_smeared (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (f : Fin k → r.slots → ℂ)
    {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
    ‖testIntegral r m (insertion r c (fun _ j => r.physicalFieldRow (f j))) S‖ ≤
      C * (Real.sqrt μ⁻¹)^k * ((Real.sqrt r.spacing)^k *
        ∏ j, Real.sqrt (r.spacing ^ 4 * ∑ i, ‖f j i‖ ^ 2)) := by
  have h := fixed_word hp ht hm S c (fun j => r.physicalFieldRow (f j)) hc hC bc
  simp only [physical_length,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at h
  exact h

end XuGap.Su2Construction
end
