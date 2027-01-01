import ChargeLimit.GLEven

/-! Uniform second-order gain in relative mass for the coefficient and its first radial derivative. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

lemma chart_mass (hp : (r,h,u) ∈ chart) (hu : ‖u‖ = 1) (ht : t ∈ Icc 0 1) :
    (r,t,u) ∈ chart := ⟨hp.1,ht,hp.2.2.1,Or.inr hu,hp.2.2.2.2⟩

lemma mass_error (hP : Regular P) (he : EvenMass P)
    (hn : 0 ≤ C) (hb : ∀ p ∈ chart, |dh (dh P) p| ≤ C)
    (hp : (r,h,u) ∈ chart) (hu : ‖u‖ = 1) :
    |P (r,h,u) - P (r,0,u)| ≤ C*h^2 := by
  have hh : h ∈ Icc 0 1 := hp.2.1
  have hc (s : ℝ) (hs : s ∈ Icc 0 h) :=
    chart_mass hp hu (show s ∈ Icc 0 1 from ⟨hs.1,hs.2.trans hh.2⟩)
  have hd (s : ℝ) (hs : s ∈ Icc 0 h) : |dh P (r,s,u)| ≤ C*h := by
    have hi : Icc 0 s ⊆ Icc 0 h := Icc_subset_Icc le_rfl hs.2
    have ht := slope_bound (f:=fun t => dh P (r,t,u)) (g:=fun t => dh (dh P) (r,t,u))
      hs.1 (fun t ht => mass_deriv hP.dh (chart_safe (hc t (hi ht))))
      (fun t ht => hb _ (hc t (hi ht)))
    rw [zero_mass hP he (chart_safe (hc 0 (left_mem_Icc.mpr hh.1))),sub_zero] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hs.2 hn)
  rw [pow_two,← mul_assoc]
  exact slope_bound hh.1 (f:=fun t => P (r,t,u)) (g:=fun t => dh P (r,t,u))
    (fun t ht => mass_deriv hP (chart_safe (hc t ht))) hd

end ChargeLimit.VectorLoop
