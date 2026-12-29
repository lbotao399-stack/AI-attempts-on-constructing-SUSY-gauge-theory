import XuGap.OriginalU05ConeHeatIndicator851
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter Topology MeasureTheory Set Polynomial
namespace XuGap.NativeSchwartz
theorem originalU05ConeHeatBorel851 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u G : X → ℝ) (a b : ℝ) (hu : Measurable u)
    (hur : ∀ x, u x ∈ Icc (0:ℝ) 1) (hG : Integrable G μ)
    (hPoly : ∀ P : ℝ[X], 0 ≤ ∫ x, G x*(P.eval (u x))^2 ∂μ) :
    0 ≤ ∫ x in {x | u x ∈ Icc a b}, G x ∂μ := by
  classical
  obtain ⟨P,hB,hL⟩ := originalU05HeatIndicatorPolynomial851 a b
  let A : Set X := {x | u x ∈ Icc a b}
  have hA : MeasurableSet A := hu measurableSet_Icc
  have hT : Tendsto (fun n => ∫ x, G x*((P n).eval (u x))^2 ∂μ)
      atTop (𝓝 (∫ x, A.indicator G x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 4*‖G x‖)
    · intro n
      apply hG.aestronglyMeasurable.mul
      exact (((P n).continuous.measurable.comp hu).pow_const 2).aestronglyMeasurable
    · exact hG.norm.const_mul _
    · intro n
      apply Eventually.of_forall
      intro x
      have hb := hB n (u x) (hur x)
      have hb' : ‖(P n).eval (u x)‖ ≤ 2 := by simpa [Real.norm_eq_abs] using hb
      rw [norm_mul,norm_pow]
      have hs : ‖(P n).eval (u x)‖^2 ≤ 4 := by nlinarith [norm_nonneg ((P n).eval (u x))]
      exact (mul_le_mul_of_nonneg_left hs (norm_nonneg (G x))).trans_eq (mul_comm _ _)
    · apply Eventually.of_forall
      intro x
      have hh := ((hL (u x) (hur x)).pow 2).const_mul (G x)
      by_cases hx : u x ∈ Icc a b
      · have hx' : x ∈ A := hx
        rw [indicator_of_mem hx']
        simpa [hx] using hh
      · have hx' : x ∉ A := hx
        rw [indicator_of_not_mem hx']
        simpa [hx] using hh
  have h0 := ge_of_tendsto (x := (atTop : Filter ℕ)) hT
    (Eventually.of_forall fun n => hPoly (P n))
  rw [integral_indicator hA] at h0
  exact h0
#print axioms originalU05ConeHeatBorel851
end XuGap.NativeSchwartz
