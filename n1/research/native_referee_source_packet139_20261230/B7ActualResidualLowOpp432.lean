import B7ActualResidualLowCore432
import OriginalActualPhysicalSpinFacts432

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 OriginalActualPairedGram432
noncomputable section
variable {n:ℕ}[NeZero n]{p q:ℕ}

theorem actualResidualSelectedLowReplacement (U:Config n)(m:ℝ)(hm:0 < m)
    (hM:IsUnit (massive U m).det)(E:Op n):
    E*actualEffectiveK U m-(m:ℂ)⁻¹ • E=
      (-(m:ℂ)⁻¹) • (E*overlap U*(massive U m)⁻¹):=
  actualResidualSelectedLowReplacementCore U m hm hM E

omit [NeZero n] in
theorem actualPhysicalChirTranspose:(chir:Op n)ᵀ=chir:=by
  -- A real Hermitian grading is symmetric.
  calc
    _=((chir:Op n).map star)ᵀ:=by rw [actualPhysicalChir_real]
    _=_:=actualPhysicalChir_hermitian

omit [NeZero n] in
theorem actualPhysicalChargeInvChirCommute:(chir:Op n)*(charge:Op n)⁻¹=(charge:Op n)⁻¹*chir:=by
  rw [actualPhysicalCharge_inv]
  simp only [Matrix.mul_assoc,actualPhysicalJChir_commute]

omit [NeZero n] in
/-- Opposite Weyl literal output rows see zero of the saturated
low projector E C⁻¹, including a genuine zero-mode projection. -/
theorem actualResidualLowLeadingOppZero (Fplus:Matrix (Fin p) (Slot n) ℂ)
    (Fminus:Matrix (Fin q) (Slot n) ℂ)(E:Op n)
    (hp:Fplus*(chir:Op n)=Fplus)(hm:Fminus*(chir:Op n)= -Fminus)
    (hE:(chir:Op n)*E=E*chir):
    Fplus*E*(charge:Op n)⁻¹*Fminusᵀ=0:=by
  have ht:(chir:Op n)*Fminusᵀ= -Fminusᵀ:=by
    calc
      _=(Fminus*(chir:Op n))ᵀ:=by rw [Matrix.transpose_mul,actualPhysicalChirTranspose]
      _=(-Fminus)ᵀ:=congrArg Matrix.transpose hm
      _=_:=by rw [Matrix.transpose_neg]
  have hcomm:(chir:Op n)*(E*(charge:Op n)⁻¹)=(E*(charge:Op n)⁻¹)*chir:=by
    calc
      _=((chir:Op n)*E)*(charge:Op n)⁻¹:=by rw [Matrix.mul_assoc]
      _=(E*(chir:Op n))*(charge:Op n)⁻¹:=by rw [hE]
      _=E*((chir:Op n)*(charge:Op n)⁻¹):=by rw [Matrix.mul_assoc]
      _=E*((charge:Op n)⁻¹*chir):=by rw [actualPhysicalChargeInvChirCommute]
      _=_:=by rw [Matrix.mul_assoc]
  let A:=Fplus*E*(charge:Op n)⁻¹*Fminusᵀ
  have hA:A= -A:=by
    unfold A
    calc
      _=(Fplus*(chir:Op n))*(E*(charge:Op n)⁻¹)*Fminusᵀ:=by rw [hp]; simp only [Matrix.mul_assoc]
      _=Fplus*((chir:Op n)*(E*(charge:Op n)⁻¹))*Fminusᵀ:=by simp only [Matrix.mul_assoc]
      _=Fplus*((E*(charge:Op n)⁻¹)*(chir:Op n))*Fminusᵀ:=by rw [hcomm]
      _=Fplus*(E*(charge:Op n)⁻¹)*((chir:Op n)*Fminusᵀ):=by simp only [Matrix.mul_assoc]
      _=_:=by rw [ht,Matrix.mul_neg]; simp only [Matrix.mul_assoc]
  ext i j
  have he:=congrArg (fun X:Matrix (Fin p) (Fin q) ℂ=>X i j) hA
  change A i j= -(A i j) at he
  have h2:(2:ℂ)*A i j=0:=by linear_combination he
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Exact original opposite-Weyl low contraction contains only the
small D remainder, no saturated same-Weyl contact. -/
theorem actualResidualLowOppReplacement (U:Config n)(m:ℝ)(hmass:0 < m)
    (hM:IsUnit (massive U m).det)(E:Op n)
    (Fplus:Matrix (Fin p) (Slot n) ℂ)(Fminus:Matrix (Fin q) (Slot n) ℂ)
    (hp:Fplus*(chir:Op n)=Fplus)(hm:Fminus*(chir:Op n)= -Fminus)
    (hE:(chir:Op n)*E=E*chir):
    Fplus*E*actualEffectiveK U m*(charge:Op n)⁻¹*Fminusᵀ=
      (-(m:ℂ)⁻¹) • (Fplus*E*overlap U*(massive U m)⁻¹*(charge:Op n)⁻¹*Fminusᵀ):=by
  have hcore:=actualResidualSelectedLowReplacementCore U m hmass hM E
  change E*actualEffectiveK U m-(m:ℂ)⁻¹ • E=
      (-(m:ℂ)⁻¹) • (E*overlap U*(massive U m)⁻¹) at hcore
  have hh:=congrArg (fun X:Op n=>Fplus*X*(charge:Op n)⁻¹*Fminusᵀ) hcore
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hh
  have hzero:=actualResidualLowLeadingOppZero Fplus Fminus E hp hm hE
  simp only [←Matrix.mul_assoc,hzero,smul_zero,sub_zero] at hh
  exact hh

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualResidualLowLeadingOppZero
#print axioms ActualU08RosterHeightCap432.actualResidualLowOppReplacement
