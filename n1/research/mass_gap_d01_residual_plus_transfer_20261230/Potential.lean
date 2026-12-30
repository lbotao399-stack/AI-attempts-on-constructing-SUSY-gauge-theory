import MassLift.Averaging

/-! Real first jets of a radial potential with arbitrary prescribed curvature at the origin. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff

abbrev Color := Fin 3 → ℝ
abbrev Curv := Fin 4 → Fin 4 → Color

def complexify : Color →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun a =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj a)

theorem partial_pot (Φ : Smooth) (μ ν : Fin 4) (x : R4) :
    partialD μ (Φ.pot ν) x = complexify (partialD μ (Φ.A ν) x) := by
  have d := (Φ.A_smooth ν).differentiable (by simp) x
  change fderiv ℝ (complexify ∘ Φ.A ν) x _ = _
  rw [fderiv_comp x complexify.differentiableAt d, complexify.fderiv]
  rfl

def flux (Φ : Smooth) : Curv :=
  fun μ ν a => (Φ.curvature μ ν 0 a).re

theorem flux_value (Φ : Smooth) (μ ν : Fin 4) (a : Fin 3) :
    (flux Φ μ ν a : ℂ) = Φ.curvature μ ν 0 a := by
  apply Complex.ext
  · rfl
  · rw [Smooth.curvature,partial_pot,partial_pot]
    fin_cases a <;> simp [cross,Smooth.pot,complexify]

theorem flux_flip (Φ : Smooth) (μ ν : Fin 4) (a : Fin 3) :
    flux Φ ν μ a = - flux Φ μ ν a := by
  have h : Φ.curvature ν μ 0 a = - Φ.curvature μ ν 0 a := by
    fin_cases a <;> simp [Smooth.curvature,cross] <;> ring
  simp only [flux,h,Complex.neg_re]

def slope (B : Curv) (ν : Fin 4) : R4 →L[ℝ] Color :=
  ∑ μ : Fin 4, (ContinuousLinearMap.proj μ).smulRight ((2:ℝ)⁻¹ • B μ ν)

theorem slope_apply (B : Curv) (ν : Fin 4) (x : R4) (a : Fin 3) :
    slope B ν x a = ∑ μ, x μ * (2:ℝ)⁻¹ * B μ ν a := by
  simp [slope,ContinuousLinearMap.sum_apply,Finset.sum_apply,mul_assoc]

theorem slope_partial (B : Curv) (μ ν : Fin 4) (x : R4) :
    partialD μ (slope B ν) x = (2:ℝ)⁻¹ • B μ ν := by
  rw [partialD,ContinuousLinearMap.fderiv]
  ext a
  rw [slope_apply, Finset.sum_eq_single μ]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem slope_radial (Φ : Smooth) (x : R4) (a : Fin 3) :
    ∑ μ, x μ * slope (flux Φ) μ x a = 0 := by
  simp only [slope_apply, Finset.mul_sum]
  suffices h : (∑ μ, ∑ ν, x μ * (x ν * (2:ℝ)⁻¹ * flux Φ ν μ a)) =
      - ∑ μ, ∑ ν, x μ * (x ν * (2:ℝ)⁻¹ * flux Φ ν μ a) by linarith
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [flux_flip Φ ν μ]
  ring

#print axioms MassLift.Color
#print axioms MassLift.Curv
#print axioms MassLift.complexify
#print axioms MassLift.partial_pot
#print axioms MassLift.flux
#print axioms MassLift.flux_value
#print axioms MassLift.flux_flip
#print axioms MassLift.slope
#print axioms MassLift.slope_apply
#print axioms MassLift.slope_partial
#print axioms MassLift.slope_radial

end MassLift
end
