import XuGap.OriginalU05ConePhysicalHeatBand851
import XuGap.OriginalU05ConeBandsAssemble851
open Set Filter MeasureTheory Polynomial
namespace XuGap.NativeSchwartz
theorem originalU05ConeOneDirection851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E p : X → ℝ)
    (hEm : Measurable E) (hpm : Measurable p) (hEn : ∀ x, 0 ≤ E x)
    (hI₀ : ∀ j : ℕ, Integrable (fun x => p x^(2*j)) μ)
    (hI₁ : ∀ j : ℕ, Integrable (fun x => E x*p x^(2*j)) μ)
    (hI₃ : ∀ j : ℕ, Integrable (fun x => (E x)^3*p x^(2*j)) μ)
    (hPoly : ∀ (j : ℕ) (P : ℝ[X]), 0 ≤ ∫ x,
      ((E x)^3*p x^(2*j)-E x*p x^(2*(j+1)))*(P.eval (Real.exp (-E x)))^2 ∂μ)
    (hzero : ∀ᵐ x ∂μ.restrict {x | E x=0}, p x=0) :
    ∀ᵐ x ∂μ, |p x| ≤ E x := by
  apply originalU05ConeBandsAssemble851 μ E p hEm (Eventually.of_forall hEn) hzero
  intro a b ha hab
  let A := {x | E x ∈ Icc (a:ℝ) (b:ℝ)}
  have hA : MeasurableSet A := hEm measurableSet_Icc
  have hE : ∀ᵐ x ∂μ.restrict A, (a:ℝ) ≤ E x ∧ E x ≤ (b:ℝ) :=
    (ae_restrict_iff' hA).2 (Eventually.of_forall fun _ h => h)
  have heven (j : ℕ) (x : X) : |p x|^(2*j) = p x^(2*j) :=
    (show Even (2*j) from ⟨j,by omega⟩).pow_abs _
  have hI₀' (j : ℕ) : Integrable (fun x => |p x|^(2*j)) (μ.restrict A) := by
    simp_rw [heven]
    exact (hI₀ j).integrableOn
  have hI₁' (j : ℕ) : Integrable (fun x => E x*|p x|^(2*j)) (μ.restrict A) := by
    simp_rw [heven]
    exact (hI₁ j).integrableOn
  have hI₃' (j : ℕ) : Integrable (fun x => (E x)^3*|p x|^(2*j)) (μ.restrict A) := by
    simp_rw [heven]
    exact (hI₃ j).integrableOn
  have hRec (j : ℕ) : (∫ x in A, E x*|p x|^(2*(j+1)) ∂μ) ≤ ∫ x in A, (E x)^3*|p x|^(2*j) ∂μ := by
    have hband := originalU05ConePhysicalHeatBand851 μ E
      (fun x => (E x)^3*p x^(2*j)-E x*p x^(2*(j+1))) (a:ℝ) (b:ℝ)
      hEm hEn ((hI₃ j).sub (hI₁ (j+1))) (hPoly j)
    change 0 ≤ ∫ x in A, (E x)^3*p x^(2*j)-E x*p x^(2*(j+1)) ∂μ at hband
    rw [integral_sub ((hI₃ j).integrableOn) ((hI₁ (j+1)).integrableOn),sub_nonneg] at hband
    simpa only [heven] using hband
  exact originalU05ConeEnergyBand851 (μ.restrict A) E (fun x=>|p x|) (a:ℝ) (b:ℝ)
    (continuous_abs.measurable.comp hpm) (fun x => abs_nonneg _) (by exact_mod_cast ha) (by exact_mod_cast hab)
    hE hI₀' hI₁' hI₃' hRec
#print axioms originalU05ConeOneDirection851
end XuGap.NativeSchwartz
