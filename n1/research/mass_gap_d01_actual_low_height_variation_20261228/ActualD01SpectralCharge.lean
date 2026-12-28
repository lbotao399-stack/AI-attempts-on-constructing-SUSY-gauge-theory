import XuGap.ActualD01SpectralProjection
import XuGap.ActualU2AdmittedSkew
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01SpectralCharge
noncomputable section
open scoped Matrix
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2SpinReality ActualU2AdmittedSkew
open ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01
variable {n:ℕ} [NeZero n]
theorem native_charge_chir : chir (n:=n)*charge=charge*chir := by
  rw [charge_eq,←mul_assoc,mul_neg,chir_J_commute,neg_mul,←neg_mul]
  noncomm_ring
theorem energy_charge_transpose (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0):
    (inverseEnergy U)ᵀ*charge=charge*inverseEnergy U := by
  let D:=overlap U
  have hDT:Dᵀ*charge=charge*D:=actual_overlap_charge_bilinear β U h
  have hDst:(star D)ᵀ*charge=charge*star D:=by
    rw [show star D=chir*D*chir from actual_overlap_star β U h]
    simp only [Matrix.transpose_mul,chir_transpose]
    calc
      _=chir*Dᵀ*(chir*charge):=by noncomm_ring
      _=chir*(Dᵀ*charge)*chir:=by rw [native_charge_chir]; noncomm_ring
      _=charge*(chir*D*chir):=by rw [hDT]; rw [←mul_assoc chir charge D,native_charge_chir]; noncomm_ring
  change (star D*D)ᵀ*charge=charge*(star D*D)
  rw [Matrix.transpose_mul,mul_assoc,hDst,←mul_assoc,hDT,mul_assoc,←actual_overlap_normal β U h]
theorem diagonal_mask_intertwines (d:Slot n→ℝ) (B:Op n) (keep:ℝ→Bool)
    (h:Matrix.diagonal (fun i=>(d i:ℂ))*B=B*Matrix.diagonal (fun i=>(d i:ℂ))):
    Matrix.diagonal (fun i=>((if keep (d i) then 1 else 0:ℝ):ℂ))*B=
      B*Matrix.diagonal (fun i=>((if keep (d i) then 1 else 0:ℝ):ℂ)) := by
  ext i j
  have hv:=congrArg (fun X:Op n=>X i j) h
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at hv
  have he:((d i:ℂ)-(d j:ℂ))*B i j=0:=by linear_combination hv
  rcases mul_eq_zero.mp he with he|he
  · have hreal:d i=d j:=by exact_mod_cast sub_eq_zero.mp he
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,hreal,mul_comm]
  · simp [Matrix.diagonal_mul,Matrix.mul_diagonal,he]
theorem energy_mask_charge_transpose (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (keep:ℝ→Bool):
    (energyMask U keep)ᵀ*charge=charge*energyMask U keep := by
  let V:=energyFrame U
  let A:=Matrix.diagonal fun i=>(energyEigen U i:ℂ)
  let E:=Matrix.diagonal fun i=>((if keep (energyEigen U i) then 1 else 0:ℝ):ℂ)
  let B:=Vᵀ*charge*V
  have hVl:star V*V=1:=energyFrame_unitary_left U
  have hVr:V*star V=1:=energyFrame_unitary_right U
  have htVl:Vᵀ*(star V)ᵀ=1:=by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hVl
  have htVr:(star V)ᵀ*Vᵀ=1:=by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hVr
  have hA:Aᵀ=A:=by simp [A]
  have hE:Eᵀ=E:=by simp [E]
  have hh:=energy_charge_transpose β U h
  have hH:inverseEnergy U=V*A*star V:=energy_spectral U
  rw [hH,Matrix.transpose_mul,Matrix.transpose_mul,hA] at hh
  have hAB:A*B=B*A:=by
    have he:=congrArg (fun X:Op n=>Vᵀ*X*V) hh
    change Vᵀ*((star V)ᵀ*(A*Vᵀ)*charge)*V=
      Vᵀ*(charge*(V*A*star V))*V at he
    calc
      _=(Vᵀ*(star V)ᵀ)*A*B:=by rw [htVl,one_mul]
      _=Vᵀ*((star V)ᵀ*(A*Vᵀ)*charge)*V:=by dsimp [B]; noncomm_ring
      _=Vᵀ*(charge*(V*A*star V))*V:=he
      _=B*A*(star V*V):=by dsimp [B]; noncomm_ring
      _=_:=by rw [hVl,mul_one]
  have hEB:E*B=B*E:=diagonal_mask_intertwines _ B keep hAB
  change (V*E*star V)ᵀ*charge=charge*(V*E*star V)
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hE]
  calc
    _=(star V)ᵀ*E*B*star V:=by dsimp [B]; rw [show (star V)ᵀ*E*(Vᵀ*charge*V)*star V=(star V)ᵀ*(E*Vᵀ)*charge*(V*star V) by noncomm_ring,hVr,mul_one]
    _=(star V)ᵀ*(E*B)*star V:=by noncomm_ring
    _=(star V)ᵀ*(B*E)*star V:=by rw [hEB]
    _=((star V)ᵀ*Vᵀ)*charge*V*E*star V:=by dsimp [B]; noncomm_ring
    _=_:=by rw [htVr,one_mul]; noncomm_ring
#print axioms native_charge_chir
#print axioms energy_charge_transpose
#print axioms diagonal_mask_intertwines
#print axioms energy_mask_charge_transpose
end
end XuGap.ActualD01SpectralCharge
