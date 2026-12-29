import XuGap.OriginalU05ConeHeatBorel851
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Filter MeasureTheory
open Polynomial
namespace XuGap.NativeSchwartz
theorem originalU05ConePhysicalHeatBand851 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E G : X → ℝ) (c C : ℝ)
    (hE : Measurable E) (hEn : ∀ x, 0 ≤ E x) (hG : Integrable G μ)
    (hPoly : ∀ P : ℝ[X], 0 ≤ ∫ x, G x*(P.eval (Real.exp (-E x)))^2 ∂μ) :
    0 ≤ ∫ x in {x | E x ∈ Icc c C}, G x ∂μ := by
  let u := fun x => Real.exp (-E x)
  have hu : Measurable u := Real.continuous_exp.measurable.comp hE.neg
  have hur (x : X) : u x ∈ Icc 0 1 := by
    refine ⟨(Real.exp_pos _).le,?_⟩
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hEn x))
  have h := originalU05ConeHeatBorel851 μ u G (Real.exp (-C)) (Real.exp (-c)) hu hur hG hPoly
  have he : {x | u x ∈ Icc (Real.exp (-C)) (Real.exp (-c))} = {x | E x ∈ Icc c C} := by
    ext x
    simp only [mem_setOf_eq,mem_Icc,u,Real.exp_le_exp,neg_le_neg_iff]
    tauto
  rwa [he] at h
#print axioms originalU05ConePhysicalHeatBand851
end XuGap.NativeSchwartz
