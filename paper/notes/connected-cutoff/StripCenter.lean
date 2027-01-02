import StripCorrection

/-! # Exact cancellation of every constant part of the strip density -/
namespace Paper.Reflection
open Occupied MeasureTheory
noncomputable section
variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
include ht

theorem centered_amplitude_zero :
    let μ := weightLaw (wilsonFamily N β hw)
    (∫ U, amplitude (opposite N) (fermionLinks U) (O U) -
      expectation β w O * amplitude (opposite N) (fermionLinks U) 1 ∂μ) = 0 := by
  intro μ
  have h := weightLaw_regular (wilsonFamily N β hw)
  have hp : (massPartition (opposite N) μ 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (weightLaw_vacuum _ _).ne'
  rw [integral_sub (amplitude_integrable _ h ht)
    ((amplitude_integrable _ h (tame_const 1)).const_mul _),integral_const_mul]
  change baseMoment (opposite N) μ O - expectation β w O *
    baseMoment (opposite N) μ (fun _ => 1) = 0
  rw [weightLaw_expectation β hw,base_vacuum _ h,div_mul_cancel₀ _ hp,sub_self]

theorem stripCorrection_sub_const (a : ℂ) :
    let u := 8 * Real.log (N.val:ℝ)^2
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := weightLaw (wilsonFamily N β hw)
    stripCorrection β hw O =
      (∫ U, ((stripWeight (opposite N) u j U : ℂ) - a) *
        (amplitude (opposite N) (fermionLinks U) (O U) -
          expectation β w O * amplitude (opposite N) (fermionLinks U) 1) ∂μ) /
        (massPartition (opposite N) (stripLaw (opposite N) u j μ) 0 : ℂ) := by
  intro u j μ
  have h := weightLaw_regular (wilsonFamily N β hw)
  have hg := (amplitude_integrable (opposite N) h ht).sub
    ((amplitude_integrable (opposite N) h (tame_const 1)).const_mul (expectation β w O))
  have hs := Complex.continuous_ofReal.comp (stripWeight_continuous (opposite N) u j)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  have hi := hg.bdd_mul hs.aestronglyMeasurable (c:=C)
    (ae_of_all μ (fun U => hC U (Set.mem_univ U)))
  simp_rw [sub_mul]
  erw [integral_sub hi (hg.const_mul a),integral_const_mul,centered_amplitude_zero β hw O ht,
    mul_zero,sub_zero]
  rfl

end
end Paper.Reflection
