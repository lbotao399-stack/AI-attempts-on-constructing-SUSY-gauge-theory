import XuGap.ActualD01EnergyFilterBound
import XuGap.ActualU2NativeQuaternionicBasis
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01HeightSourceBound
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection
open ActualD01EnergyFilterBound ActualU2NativeQuaternionicBasis
variable {n:ℕ} [NeZero n]
theorem euc_mul (A B:Op n) (x:Euc n):
    Matrix.toEuclideanLin (A*B) x=Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp only [Matrix.toEuclideanLin_apply]
  change ((A*B)*ᵥ (fun j=>x j)) i=(A*ᵥ (B*ᵥ fun j=>x j)) i
  rw [Matrix.mulVec_mulVec]
theorem euc_op_bound (A:Op n) (x:Euc n):‖Matrix.toEuclideanLin A x‖≤‖A‖*‖x‖ := by
  let L:Euc n→L[ℂ]Euc n:=(Matrix.toEuclideanLin A).toContinuousLinearMap
  change ‖L x‖≤‖L‖*‖x‖
  exact L.le_opNorm x
theorem centered_height_factor (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)) (c:ℝ):
    heightProjection U c*centeredInverse U=
      ((overlap U)⁻¹*heightProjection U c)*
        (inverseEnergy U*centeredInverse U*heightProjection U c)*
        (star ((overlap U)⁻¹)*heightProjection U c) := by
  let T:Op n:=(overlap U)⁻¹
  let H:=inverseEnergy U
  let K:=centeredInverse U
  let E:=heightProjection U c
  have hE:E*E=E:=energyMask_idempotent U _
  have hEs:star E=E:=energyMask_selfadjoint U _
  have hEK:E*K=K*E:=(energyMask_commutes U _ K (energy_inverse_commutes β U h hu)).eq
  have hET:E*T=T*E:=by
    change E*((overlap U)⁻¹)=(overlap U)⁻¹*E
    have hh:T=K+1:=by dsimp [T,K,centeredInverse]; abel
    change E*T=T*E
    rw [hh,mul_add,add_mul,hEK,mul_one,one_mul]
  have hETs:E*star T=star T*E:=by
    have hh:=congrArg star hET
    rw [star_mul,star_mul,hEs] at hh
    exact hh.symm
  have hEH:E*H=H*E:=(energyMask_commutes U _ H (Commute.refl H)).eq
  have hHT:H*T=T*H:=by
    have hh:T=K+1:=by dsimp [T,K,centeredInverse]; abel
    rw [hh,mul_add,add_mul,(energy_inverse_commutes β U h hu).eq,mul_one,one_mul]
  have hKT:K*T=T*K:=by dsimp [K,T,centeredInverse]; noncomm_ring
  have hI:H*(star T*T)=1:=actual_energy_inverse β U h hu
  have hIl:(star T*T)*H=1:=Matrix.mul_eq_one_comm.mp hI
  have hTT:T*star T=star T*T:=by
    have hh:T+star T=1+1:=actual_inverse_circle β U h hu
    have ht:star T=(1+1)-T:=by rw [←hh]; abel
    rw [ht]; noncomm_ring
  have hh:T*H*star T=1:=by
    rw [hHT.symm,mul_assoc,hTT,hI]
  change E*K=(T*E)*(H*K*E)*(star T*E)
  have hKs:star T*K=K*star T:=by
    have ht:star T=(1+1)-T:=by rw [←actual_inverse_circle β U h hu]; abel
    rw [ht]; dsimp [K,T,centeredInverse]; noncomm_ring
  have hi:E*K*E=E*K:=by rw [hEK,mul_assoc,hE]
  calc
    _=(T*H*star T)*(E*K):=by rw [hh,one_mul]
    _=T*H*(star T*E)*K:=by noncomm_ring
    _=T*H*(E*star T)*K:=by rw [hETs]
    _=T*H*E*(star T*K):=by noncomm_ring
    _=T*(H*E)*K*star T:=by rw [hKs]; noncomm_ring
    _=T*(E*H)*K*star T:=by rw [hEH]
    _=T*H*(E*K)*star T:=by rw [hEH]; noncomm_ring
    _=T*H*(E*K*E)*star T:=by rw [hi]
    _=T*H*(E*K)*(E*star T):=by noncomm_ring
    _=T*H*(E*K)*(star T*E):=by rw [hETs]
    _=T*E*H*K*E*(star T*E):=by
      have hj:E*K*E=E*K:=hi
      calc
        _=T*H*(E*K*E)*(star T*E):=by rw [hj]
        _=T*(H*E)*K*E*(star T*E):=by noncomm_ring
        _=_:=by rw [←hEH]; noncomm_ring
    _=_:=by noncomm_ring
theorem actual_height_bilinear_bound (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (c:ℝ) (hc:0≤c) (hc1:c≤1) (x y:Euc n):
    ‖⟪x,Matrix.toEuclideanLin (heightProjection U c*centeredInverse U) y⟫_ℂ‖≤
      c * ‖Matrix.toEuclideanLin (star ((overlap U)⁻¹)*heightProjection U c) x‖ *
      ‖Matrix.toEuclideanLin (star ((overlap U)⁻¹)*heightProjection U c) y‖ := by
  let T:Op n:=(overlap U)⁻¹
  let E:=heightProjection U c
  let S:=inverseEnergy U*centeredInverse U*E
  let L:=Matrix.toEuclideanLin (star T*E) x
  let R:=Matrix.toEuclideanLin (star T*E) y
  have hEs:star E=E:=energyMask_selfadjoint U _
  have hETs:E*star T=star T*E:=by
    have hEK:E*centeredInverse U=centeredInverse U*E:=(energyMask_commutes U _ _ (energy_inverse_commutes β U h hu)).eq
    have hET:E*T=T*E:=by
      have hh:T=centeredInverse U+1:=by dsimp [T,centeredInverse]; abel
      rw [hh,mul_add,add_mul,hEK,mul_one,one_mul]
    have hh:=congrArg star hET
    rw [star_mul,star_mul,hEs] at hh
    exact hh.symm
  rw [centered_height_factor β U h hu c,euc_mul,euc_mul]
  rw [←LinearMap.adjoint_inner_left,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  -- regroup left and right physical inverse factors
  have hleft:star (T*E)=star T*E:=by rw [star_mul,hEs,hETs]
  change ‖⟪Matrix.toEuclideanLin (star (T*E)) x,Matrix.toEuclideanLin S R⟫_ℂ‖≤c*‖L‖*‖R‖
  rw [hleft]
  change ‖⟪L,Matrix.toEuclideanLin S R⟫_ℂ‖≤_
  calc
    _≤‖L‖*‖Matrix.toEuclideanLin S R‖:=norm_inner_le_norm _ _
    _≤‖L‖*(‖S‖*‖R‖):=mul_le_mul_of_nonneg_left (euc_op_bound S R) (norm_nonneg _)
    _≤‖L‖*(c*‖R‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (height_centered_energy_norm β U h hu c hc hc1) (norm_nonneg _)) (norm_nonneg _)
    _=_:=by ring
#print axioms euc_mul
#print axioms euc_op_bound
#print axioms centered_height_factor
#print axioms actual_height_bilinear_bound
end
end XuGap.ActualD01HeightSourceBound
