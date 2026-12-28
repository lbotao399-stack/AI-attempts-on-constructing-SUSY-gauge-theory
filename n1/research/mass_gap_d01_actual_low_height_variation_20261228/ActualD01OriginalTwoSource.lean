import XuGap.CenteredEquation
import XuGap.ActualD01SpectralProjection
import XuGap.ActualU2SpinReality
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01OriginalTwoSource
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection ActualU2SpinReality
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
variable {n:ℕ} [NeZero n]
/-- The only source convention is the original ordered two-row word.
The row u is first and v second. No vacuum quotient is used. -/
theorem original_two_word (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (u v:Slot n→ℂ):
    fieldWord U masslessTuning 2 ![u,v]=
      ((v ᵥ* ((overlap U)⁻¹*(-charge))) ⬝ᵥ u)*vacuum U masslessTuning := by
  let T:Op n:=(overlap U)⁻¹
  let z:=v ᵥ* (T*(-charge))
  have hz:z ᵥ* (charge*overlap U)=v := by
    unfold z
    rw [Matrix.vecMul_vecMul]
    have hc:(-charge:Op n)*charge=1:=by rw [neg_mul,charge_square,neg_neg]
    obtain ⟨hl,hr⟩:=inverse_two_sided _ hu
    rw [show T*(-charge)*(charge*overlap U)=T*((-charge)*charge)*overlap U by noncomm_ring,hc,mul_one,hl,Matrix.vecMul_one]
  have hword:fieldWord U masslessTuning 2 ![u,v]=original U (raw v (raw u 1)) := by
    rw [original,←field_read]
    simp [blade,raw_apply,gen,ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail]
  rw [hword]
  conv_lhs => rw [←hz,←original_remove h,remove_raw,remove_empty,map_zero,sub_zero,map_smul,original_empty,smul_eq_mul]
theorem charge_chir_commutes : chir (n:=n)*charge=charge*chir := by
  rw [charge_eq,←mul_assoc,mul_neg,chir_J_commute,neg_mul,←neg_mul]
  noncomm_ring
theorem opposite_charge_contact_zero (u v:Slot n→ℂ)
    (hu:u ᵥ* chir=u) (hv:v ᵥ* chir= -v):
    (v ᵥ* (-charge)) ⬝ᵥ u=0 := by
  have hc:chir *ᵥ u=u:=by rwa [←Matrix.vecMul_transpose,chir_transpose]
  have hcv:(v ᵥ* (-charge)) ᵥ* chir= -(v ᵥ* (-charge)) := by
    have hcomm:(-charge:Op n)*chir=chir*(-charge):=by rw [neg_mul,mul_neg,charge_chir_commutes]
    rw [Matrix.vecMul_vecMul,hcomm,←Matrix.vecMul_vecMul,hv,Matrix.neg_vecMul]
  have hh:(v ᵥ* (-charge)) ⬝ᵥ u= -((v ᵥ* (-charge)) ⬝ᵥ u) := by
    calc
      _=(v ᵥ* (-charge)) ⬝ᵥ (chir *ᵥ u):=by rw [hc]
      _=((v ᵥ* (-charge)) ᵥ* chir) ⬝ᵥ u:=by rw [Matrix.dotProduct_mulVec]
      _=_:=by rw [hcv,neg_dotProduct]
  linear_combination hh/2
theorem opposite_original_two_word (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hD:IsUnit (overlap U)) (u v:Slot n→ℂ)
    (hu:u ᵥ* chir=u) (hv:v ᵥ* chir= -v):
    fieldWord U masslessTuning 2 ![u,v]=
      ((v ᵥ* (centeredInverse U*(-charge))) ⬝ᵥ u)*vacuum U masslessTuning := by
  rw [original_two_word β U h hD]
  unfold centeredInverse
  rw [sub_mul,one_mul,Matrix.vecMul_sub,sub_dotProduct,opposite_charge_contact_zero u v hu hv,sub_zero]
theorem height_chiral_plus (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (c:ℝ) (u:Slot n→ℂ) (hu:u ᵥ* chir=u):
    (u ᵥ* heightProjection U c) ᵥ* chir=u ᵥ* heightProjection U c := by
  have hc:=energyMask_commutes U (fun x=>decide (x=c^2)) chir (energy_chir_commutes β U h)
  change Commute (heightProjection U c) chir at hc
  rw [Matrix.vecMul_vecMul,hc.eq,←Matrix.vecMul_vecMul,hu]
theorem actual_height_opposite_word (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hD:IsUnit (overlap U)) (c:ℝ) (u v:Slot n→ℂ)
    (hu:u ᵥ* chir=u) (hv:v ᵥ* chir= -v):
    fieldWord U masslessTuning 2 ![u ᵥ* heightProjection U c,v]=
      ((v ᵥ* (centeredInverse U*(-charge))) ⬝ᵥ (u ᵥ* heightProjection U c))*vacuum U masslessTuning :=
  opposite_original_two_word β U h hD _ _ (height_chiral_plus β U h c u hu) hv
#print axioms original_two_word
#print axioms charge_chir_commutes
#print axioms opposite_charge_contact_zero
#print axioms opposite_original_two_word
#print axioms height_chiral_plus
#print axioms actual_height_opposite_word
end
end XuGap.ActualD01OriginalTwoSource
