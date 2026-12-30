import XuGap.WardResolventTree

/-!
# Necessary weight on every cell

The inequality is in the direction needed to test a proposed
comparison on any coarse partition, before any refinement.
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardResolvent

variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) (k : ℝ)

theorem cell_jensen (hi : Integrable X μ)
    (he : Integrable (fun x => Real.exp (-(k*X x))) μ) (s : Set Ω) :
    μ.real s * Real.exp (-(k*average μ X s)) ≤
      ∫ x in s, Real.exp (-(k*X x)) ∂μ := by
  let a := average μ X s
  have hL : IntegrableOn (fun x => k * (a - X x)) s μ :=
    ((integrable_const a).sub hi.integrableOn).const_mul k
  have hR : IntegrableOn (fun x => Real.exp (k*a) * Real.exp (-(k*X x))) s μ :=
    he.integrableOn.const_mul _
  have h : (∫ x in s, k * (a - X x) + 1 ∂μ) ≤
      ∫ x in s, Real.exp (k*a) * Real.exp (-(k*X x)) ∂μ := by
    refine integral_mono (hL.add (integrable_const _)) hR ?_
    intro x
    change k * (a - X x) + 1 ≤ Real.exp (k*a) * Real.exp (-(k*X x))
    rw [← Real.exp_add,← sub_eq_add_neg,← mul_sub]
    exact Real.add_one_le_exp _
  rw [integral_add hL (integrable_const _),integral_const_mul, integral_const_mul,
    integral_sub (integrable_const _) hi.integrableOn,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,← average_mul,show average μ X s = a from rfl,sub_self,
    mul_zero,zero_add,mul_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀' (Real.exp_pos _)]
  exact h

#print axioms XuGap.WardResolvent.cell_jensen

end XuGap.WardResolvent
