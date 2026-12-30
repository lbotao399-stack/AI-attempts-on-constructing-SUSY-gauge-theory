import OriginalActualOwnerEnergyExponential851
import Mathlib.Analysis.Complex.Norm

/-! Original §11.1 compulsory scalar product. Every actual frozen link
contributes the same sg^-1, every paired local determinant row once,
actual likelihood/profile/Haar factors of modulus at most one. The
same original seed count controls only their finite native support.
No independent hSc aggregate or a second physical normalizer. -/
namespace XuGap.ActualCompulsoryScalarProduct851
open scoped BigOperators
noncomputable section
variable {F D L:Type}

def compulsorySc (frozen:Finset F)(detRows:Finset D)(physical:Finset L)
    (sg:ℂ)(detLog:D→ℂ)(factor:L→ℂ):ℂ:=
  (∏ _∈frozen,sg⁻¹)*(∏ d∈detRows,Complex.exp (detLog d))*(∏ l∈physical,factor l)

theorem actualCompulsoryScBound (frozen:Finset F)(detRows:Finset D)(physical:Finset L)
    (sg:ℂ)(detLog:D→ℂ)(factor:L→ℂ)(G P Bf Bd:ℝ)(N:ℕ)
    (hG:0≤G)(hP:0≤P)(hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀ d∈detRows,(detLog d).re≤P)
    (hfactor:∀ l∈physical,‖factor l‖≤1)
    (hF:(frozen.card:ℝ)≤Bf*(N:ℝ))(hD:(detRows.card:ℝ)≤Bd*(N:ℝ)):
    ‖compulsorySc frozen detRows physical sg detLog factor‖≤Real.exp ((G*Bf+P*Bd)*(N:ℝ)):=by
  have hf:‖∏ _∈frozen,sg⁻¹‖≤Real.exp (G*(frozen.card:ℝ)):=by
    rw [Complex.norm_prod]
    calc
      _≤∏ _∈frozen,Real.exp G:=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun _ _=>hsg)
      _=_:=by rw [←Real.exp_sum]; simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hd:‖∏ d∈detRows,Complex.exp (detLog d)‖≤Real.exp (P*(detRows.card:ℝ)):=by
    rw [Complex.norm_prod]
    calc
      _≤∏ _∈detRows,Real.exp P:=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun d hd=>by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (hdet d hd))
      _=_:=by rw [←Real.exp_sum]; simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hp:‖∏ l∈physical,factor l‖≤1:=by
    rw [Complex.norm_prod]
    calc
      _≤∏ _∈physical,(1:ℝ):=Finset.prod_le_prod (fun _ _=>norm_nonneg _) hfactor
      _=1:=Finset.prod_const_one
  unfold compulsorySc
  rw [Complex.norm_mul,Complex.norm_mul]
  calc
    _≤(Real.exp (G*(frozen.card:ℝ))*Real.exp (P*(detRows.card:ℝ)))*1:=
      mul_le_mul (mul_le_mul hf hd (norm_nonneg _) (Real.exp_nonneg _)) hp (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _≤_:=by
      rw [mul_one,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh₁:=mul_le_mul_of_nonneg_left hF hG
      have hh₂:=mul_le_mul_of_nonneg_left hD hP
      nlinarith only [hh₁,hh₂]

end
end XuGap.ActualCompulsoryScalarProduct851
#print axioms XuGap.ActualCompulsoryScalarProduct851.actualCompulsoryScBound
