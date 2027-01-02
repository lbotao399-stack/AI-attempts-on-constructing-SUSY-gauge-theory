import Su2Construction.TestData

/-! Products use concatenation in the original Grassmann algebra.
The two suprema remain on the same gauge domain. -/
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

theorem blade_append {I : Type} {k l : ℕ} (f : Fin k → Test I) (g : Fin l → Test I) :
    blade (Fin.append f g) = blade f * blade g := by
  unfold blade
  rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_add, List.prod_append]
  simp only [Fin.append_left, Fin.append_right, ExteriorAlgebra.ιMulti_apply]

theorem Presentation.nonneg (h : Presentation r μ P s) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | word _ _ _ _ _ _ hC hL _ _ =>
    exact mul_nonneg hC (Finset.prod_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (hL j))
  | add _ _ hp hq => exact add_nonneg hp hq
  | agree _ _ hp => exact hp

theorem Presentation.words {k l : ℕ} (c d : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (g : r.gaugeConfig → Fin l → r.slots → ℂ)
    (C D : ℝ) (L : Fin k → ℝ) (K : Fin l → ℝ)
    (hc : Measurable c) (hf : Measurable f) (hC : 0 ≤ C) (hL : ∀ i, 0 ≤ L i)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i)
    (hd : Measurable d) (hg : Measurable g) (hD : 0 ≤ D) (hK : ∀ i, 0 ≤ K i)
    (bd : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖d U‖ ≤ D)
    (bg : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (g U i) ≤ K i) :
    Presentation r μ (insertion r c f * insertion r d g)
      ((C * ∏ j, (Real.sqrt μ⁻¹ * L j)) * (D * ∏ j, (Real.sqrt μ⁻¹ * K j))) := by
  let a := fun U => Fin.append (f U) (g U)
  have ha : Measurable a := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i => simpa only [a,Fin.append_left] using measurable_pi_iff.mp hf i
    | right i => simpa only [a,Fin.append_right] using measurable_pi_iff.mp hg i
  have hh : ∀ i, 0 ≤ Fin.append L K i := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hL i
    | right i => simpa only [Fin.append_right] using hK i
  have hb : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (a U i) ≤ Fin.append L K i := by
    intro U hU i
    cases i using Fin.addCases with
    | left i => simpa only [a, Fin.append_left] using bf U hU i
    | right i => simpa only [a, Fin.append_right] using bg U hU i
  have h := Presentation.word (r := r) (μ := μ) (c * d) a (C * D) (Fin.append L K)
    (hc.mul hd) ha (mul_nonneg hC hD) hh (fun U hU => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul (bc U hU) (bd U hU) (norm_nonneg _) hC) hb
  rw [Fin.prod_univ_add] at h
  simp only [Fin.append_left,Fin.append_right] at h
  rw [mul_mul_mul_comm C _ D]
  exact h.agree fun U _ => by
    simp only [insertion,a,Pi.mul_apply,blade_append,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (c U)]

theorem Presentation.mul (h : Presentation r μ P s) (h' : Presentation r μ Q t) :
    Presentation r μ (P * Q) (s * t) := by
  induction h with
  | zero => simpa using (Presentation.zero (r := r) (μ := μ))
  | add _ _ hp hq => rw [add_mul,add_mul]; exact hp.add hq
  | agree ha _ hP => exact hP.agree fun U hu => by simp only [Pi.mul_apply,ha U hu]
  | word c f C L hc hf hC hL bc bf =>
    induction h' with
    | zero => simpa using (Presentation.zero (r := r) (μ := μ))
    | add _ _ hp hq => rw [mul_add,mul_add]; exact hp.add hq
    | agree ha _ hP => exact hP.agree fun U hu => by simp only [Pi.mul_apply,ha U hu]
    | word d g D K hd hg hD hK bd bg =>
      exact words c d f g C D L K hc hf hC hL bc bf hd hg hD hK bd bg

theorem Presentation.unit (r : FixedRegulator) (μ : ℝ) :
    Presentation r μ 1 1 := by
  have h := Presentation.word (r := r) (μ := μ) (fun _ => 1)
    (fun _ (_ : Fin 0) => 0) 1 (fun _ => 0) measurable_const measurable_const
    zero_le_one (fun i => le_rfl) (fun U _ => (norm_one).le) (fun U _ i => Fin.elim0 i)
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at h
  exact h.agree fun U _ => by simp [insertion,blade,ExteriorAlgebra.ιMulti_apply]

theorem Presentation.smul (h : Presentation r μ P s) (z : ℂ) :
    Presentation r μ (z • P) (‖z‖ * s) := by
  induction h with
  | zero => simp only [smul_zero,mul_zero]; exact .zero
  | add _ _ hp hq => rw [smul_add,mul_add]; exact hp.add hq
  | agree ha _ hP => exact hP.agree fun U hu => by simp only [Pi.smul_apply,ha U hu]
  | word c f C L hc hf hC hL bc bf =>
    rw [← mul_assoc]
    refine (Presentation.word (r := r) (μ := μ) (fun U => z * c U) f (‖z‖ * C) L
      (measurable_const.mul hc) hf (mul_nonneg (norm_nonneg _) hC) hL ?_ bf).agree ?_
    · intro U hu
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bc U hu) (norm_nonneg _)
    · intro U _
      simp only [Pi.smul_apply,insertion,smul_smul]

end XuGap.Su2Construction
end
