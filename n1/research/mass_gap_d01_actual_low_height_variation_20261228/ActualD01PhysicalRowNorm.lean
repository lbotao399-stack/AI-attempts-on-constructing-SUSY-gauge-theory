import XuGap.ActualD01SpectralCharge
import XuGap.ActualD01HeightSourceBound
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01PhysicalRowNorm
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2AdmittedSkew ActualU2GWAlgebra
open ActualD01NativeInverse ActualD01SpectralProjection ActualD01SpectralCharge ActualD01HeightSourceBound
open ActualU2NativeQuaternionicBasis ActualU2JDet
variable {n:ℕ} [NeZero n]
def rowEuc (f:Slot n→ℂ):Euc n:=(WithLp.equiv 2 (Slot n→ℂ)).symm f
theorem rowEuc_apply (f:Slot n→ℂ) (i:Slot n):rowEuc f i=f i:=rfl
theorem row_euc_dot (f g:Slot n→ℂ):
    ⟪cvec (rowEuc f),rowEuc g⟫_ℂ=f⬝ᵥ g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,cvec_apply,rowEuc_apply,mul_comm]
theorem conjugate_norm (x:Euc n):‖cvec x‖=‖x‖ := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp [cvec_apply]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp [cvec_apply]
theorem normal_euc_norm (A:Op n) (h:star A*A=A*star A) (x:Euc n):
    ‖Matrix.toEuclideanLin A x‖=‖Matrix.toEuclideanLin (star A) x‖ := by
  have hh:⟪Matrix.toEuclideanLin A x,Matrix.toEuclideanLin A x⟫_ℂ=
      ⟪Matrix.toEuclideanLin (star A) x,Matrix.toEuclideanLin (star A) x⟫_ℂ := by
    rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,←euc_mul]
    symm
    rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,←euc_mul]
    change ⟪x,Matrix.toEuclideanLin (star (star A)*star A) x⟫_ℂ=⟪x,Matrix.toEuclideanLin (star A*A) x⟫_ℂ
    rw [star_star,h]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  have hr:‖Matrix.toEuclideanLin A x‖^2=‖Matrix.toEuclideanLin (star A) x‖^2:=by exact_mod_cast hh
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A x),norm_nonneg (Matrix.toEuclideanLin (star A) x)]
theorem unitary_euc_norm (A:Op n) (h:star A*A=1) (x:Euc n):
    ‖Matrix.toEuclideanLin A x‖=‖x‖ := by
  have hh:⟪Matrix.toEuclideanLin A x,Matrix.toEuclideanLin A x⟫_ℂ=⟪x,x⟫_ℂ:=by
    rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,←euc_mul]
    change ⟪x,Matrix.toEuclideanLin (star A*A) x⟫_ℂ=_
    rw [h]
    congr 1
    ext i
    simp [Matrix.toEuclideanLin_apply]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  have hr:‖Matrix.toEuclideanLin A x‖^2=‖x‖^2:=by exact_mod_cast hh
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A x),norm_nonneg x]
theorem charge_unitarity : star (charge (n:=n))*charge=1 := by
  rw [charge_eq,star_mul,star_neg,actual_chir_star]
  rw [show star (J:Op n)= -J by
    rw [Matrix.star_eq_conjTranspose]; change ((J:Op n).map star)ᵀ=_; rw [J_real,J_transpose]]
  rw [neg_neg]
  calc
    _= -(chir*J*J*chir):=by noncomm_ring
    _=1:=by rw [mul_assoc chir J J,J_square,mul_neg,mul_one,neg_mul,neg_neg,actual_chir_sq]
theorem charge_real_matrix : (charge (n:=n)).map star=charge := by
  rw [charge_eq]
  have hchir:(chir (n:=n)).map star=chir:=by
    have hh:=congrArg Matrix.transpose (actual_chir_star (n:=n))
    change (((chir (n:=n)).map star)ᵀ)ᵀ=chirᵀ at hh
    rw [Matrix.transpose_transpose,chir_transpose] at hh
    exact hh
  rw [show ((-J*chir:Op n)).map star=((-J:Op n).map star)*(chir.map star) from Matrix.map_mul (f:=starRingEnd ℂ),hchir]
  have hJ:((-J:Op n).map star)= -J:=by
    ext i j
    have hh:=congrArg (fun A:Op n=>A i j) (J_real (n:=n))
    change star (J i j)=J i j at hh
    change star (-(J i j))= -(J i j)
    rw [star_neg,hh]
  rw [hJ]
theorem inverse_charge_transpose (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)):
    ((overlap U)⁻¹)ᵀ*charge=charge*(overlap U)⁻¹ := by
  let D:=overlap U
  let T:=D⁻¹
  obtain ⟨hl,hr⟩:=inverse_two_sided D hu
  have hDT:Dᵀ*charge=charge*D:=actual_overlap_charge_bilinear β U h
  have ht:Tᵀ*Dᵀ=1:=by simpa [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hr
  change Tᵀ*charge=charge*T
  calc
    _=Tᵀ*charge*(D*T):=by rw [hr,mul_one]
    _=Tᵀ*(charge*D)*T:=by noncomm_ring
    _=Tᵀ*(Dᵀ*charge)*T:=by rw [hDT]
    _=(Tᵀ*Dᵀ)*charge*T:=by noncomm_ring
    _=_:=by rw [ht,one_mul]
theorem inverse_height_charge_transpose (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (c:ℝ):
    ((overlap U)⁻¹*heightProjection U c)ᵀ*charge=charge*((overlap U)⁻¹*heightProjection U c) := by
  let T:= (overlap U)⁻¹
  let E:=heightProjection U c
  have hT:Tᵀ*charge=charge*T:=inverse_charge_transpose β U h hu
  have hE:Eᵀ*charge=charge*E:=energy_mask_charge_transpose β U h _
  have hEK:E*centeredInverse U=centeredInverse U*E:=(energyMask_commutes U _ _ (energy_inverse_commutes β U h hu)).eq
  have hET:E*T=T*E:=by
    have hh:T=centeredInverse U+1:=by dsimp [T,centeredInverse]; abel
    rw [hh,mul_add,add_mul,hEK,mul_one,one_mul]
  change (T*E)ᵀ*charge=charge*(T*E)
  rw [Matrix.transpose_mul,mul_assoc,hT,←mul_assoc,hE,mul_assoc,hET]
theorem inverse_height_normal (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (c:ℝ):
    star ((overlap U)⁻¹*heightProjection U c)*((overlap U)⁻¹*heightProjection U c)=
      ((overlap U)⁻¹*heightProjection U c)*star ((overlap U)⁻¹*heightProjection U c) := by
  let T:Op n:=(overlap U)⁻¹
  let E:=heightProjection U c
  have hEs:star E=E:=energyMask_selfadjoint U _
  have hE:E*E=E:=energyMask_idempotent U _
  have hEK:E*centeredInverse U=centeredInverse U*E:=(energyMask_commutes U _ _ (energy_inverse_commutes β U h hu)).eq
  have hET:E*T=T*E:=by
    have hh:T=centeredInverse U+1:=by dsimp [T,centeredInverse]; abel
    rw [hh,mul_add,add_mul,hEK,mul_one,one_mul]
  have hETs:E*star T=star T*E:=by
    have hh:=congrArg star hET
    rw [star_mul,star_mul,hEs] at hh
    exact hh.symm
  have ht:star T=(1+1)-T:=by rw [←actual_inverse_circle β U h hu]; abel
  have hTT:star T*T=T*star T:=by rw [ht]; noncomm_ring
  change star (T*E)*(T*E)=(T*E)*star (T*E)
  rw [star_mul,hEs]
  calc
    _=E*(star T*T)*E:=by noncomm_ring
    _=E*(T*star T)*E:=by rw [hTT]
    _=(E*T)*(star T*E):=by noncomm_ring
    _=(T*E)*(E*star T):=by rw [hET,←hETs]
def physicalInverseRowNorm (U:Config n) (c:ℝ) (f:Slot n→ℂ):ℝ :=
  ‖rowEuc (f ᵥ* ((overlap U)⁻¹*heightProjection U c))‖
theorem row_inverse_dual_norm (U:Config n) (c:ℝ) (f:Slot n→ℂ):
    ‖Matrix.toEuclideanLin (star ((overlap U)⁻¹*heightProjection U c)) (cvec (rowEuc f))‖=
      physicalInverseRowNorm U c f := by
  have hh:Matrix.toEuclideanLin (star ((overlap U)⁻¹*heightProjection U c)) (cvec (rowEuc f))=
      cvec (rowEuc (f ᵥ* ((overlap U)⁻¹*heightProjection U c))) := by
    ext i
    simp only [Matrix.toEuclideanLin_apply,cvec_apply,rowEuc_apply]
    change (star ((overlap U)⁻¹*heightProjection U c)*ᵥ fun j=>star (f j)) i=star ((f ᵥ*((overlap U)⁻¹*heightProjection U c)) i)
    simp [Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.star_eq_conjTranspose,star_sum,star_mul,mul_comm]
  rw [hh,conjugate_norm]
  rfl
#print axioms rowEuc_apply
#print axioms row_euc_dot
#print axioms conjugate_norm
#print axioms normal_euc_norm
#print axioms unitary_euc_norm
#print axioms charge_unitarity
#print axioms charge_real_matrix
#print axioms inverse_charge_transpose
#print axioms inverse_height_charge_transpose
#print axioms inverse_height_normal
#print axioms row_inverse_dual_norm
end
end XuGap.ActualD01PhysicalRowNorm
