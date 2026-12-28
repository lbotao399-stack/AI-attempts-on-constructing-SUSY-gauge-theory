import XuGap.ActualBroadWeight

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace
namespace XuGap

theorem actualBroadWeight_rescale (h A : Momentum→ℝ)
    (n : ℕ) {r τ : ℝ} (_hr : 0<r) (hτ : 0<τ) :
    (∫ x,actualBroadWeight h n x*A (r • shellShift τ x)) =
      (1+(n:ℝ))^5 * ∫ y,h y*A (shellShift (τ/(r*(1+(n:ℝ)))) y) := by
  let s : ℝ := 1+(n:ℝ)
  have hs : 0<s := by unfold s; positivity
  let B (x:Momentum) := h x*A (shellShift (τ/(r*s)) x)
  have hdim : Module.finrank ℝ Momentum=4 := by simp [Momentum,EuclideanSpace]
  have heq (x:Momentum) : actualBroadWeight h n x*A (r • shellShift τ x)=s*B (s⁻¹ • x) := by
    unfold actualBroadWeight B s
    rw [shellShift_apply,shellShift_apply,smul_smul,smul_smul]
    have he : r * (-(2*π)*τ⁻¹) = (-(2*π)*(τ/(r*(1+(n:ℝ))))⁻¹) * (1+(n:ℝ))⁻¹ := by
      field_simp [hτ.ne',hs.ne']
      ring
    rw [he]
    ring_nf
  simp_rw [heq,integral_const_mul]
  have H := (volume:Measure Momentum).integral_comp_smul_of_nonneg B s⁻¹ (hR:=inv_nonneg.mpr hs.le)
  rw [hdim] at H
  rw [H,inv_pow,inv_inv,smul_eq_mul]
  change s*(s^4*∫ y,B y)=s^5*∫ y,B y
  ring

theorem actualBroadWeight_bound_fromPositive (h : Momentum→ℝ)
    {r : ℝ} (hr : 0<r) (A : Momentum→ℝ) {C : ℝ} (hC : 0≤C)
    (hBound : ∀ σ:ℝ,0<σ→(∫ x,h x*A (shellShift σ x))≤C*√σ) (n:ℕ) :
    ∃ D:ℝ,0≤D ∧ ∀ τ:ℝ,0<τ→
      (∫ x,actualBroadWeight h n x*A (r • shellShift τ x))≤D*√τ := by
  let s : ℝ := 1+(n:ℝ)
  have hs : 0<s := by unfold s; positivity
  refine ⟨s^5*C/√(r*s), by positivity,?_⟩
  intro τ hτ
  rw [actualBroadWeight_rescale h A n hr hτ]
  have hb := hBound (τ/(r*s)) (div_pos hτ (mul_pos hr hs))
  change s^5*(∫ y,h y*A (shellShift (τ/(r*s)) y))≤_
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [Real.sqrt_div hτ.le]
  ring

#print axioms XuGap.actualBroadWeight_rescale
#print axioms XuGap.actualBroadWeight_bound_fromPositive
end XuGap