import XuGap.ActualD01SingularOpposite
import XuGap.ActualD01PhysicalRowNorm
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01OriginalHeightBound
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection ActualD01SpectralCharge
open ActualD01OriginalTwoSource ActualD01SingularOpposite ActualD01HeightSourceBound ActualD01PhysicalRowNorm
open ActualU2NativeQuaternionicBasis
variable {n:ℕ} [NeZero n]
theorem charge_partner_inverse_norm (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (c:ℝ) (f:Slot n→ℂ):
    ‖Matrix.toEuclideanLin (star ((overlap U)⁻¹*heightProjection U c))
      (Matrix.toEuclideanLin (-charge) (rowEuc f))‖=physicalInverseRowNorm U c f := by
  let B:Op n:=(overlap U)⁻¹*heightProjection U c
  have hB:Bᵀ*charge=charge*B:=inverse_height_charge_transpose β U h hu c
  have hBbar:=congrArg (fun X:Op n=>X.map star) hB
  change (Bᵀ*charge).map star=(charge*B).map star at hBbar
  rw [show ((Bᵀ*charge:Op n)).map star=(Bᵀ.map star)*(charge.map star) from Matrix.map_mul (f:=starRingEnd ℂ),
    show ((charge*B:Op n)).map star=(charge.map star)*(B.map star) from Matrix.map_mul (f:=starRingEnd ℂ),charge_real_matrix] at hBbar
  have hBC:star B*charge=charge*B.map star:=by
    change (B.map star)ᵀ*charge=charge*B.map star
    exact hBbar
  have hn:star (-charge:Op n)*(-charge)=1:=by rw [star_neg,neg_mul,mul_neg,neg_neg,charge_unitarity]
  change ‖Matrix.toEuclideanLin (star B) (Matrix.toEuclideanLin (-charge) (rowEuc f))‖=_
  rw [←euc_mul,mul_neg,hBC,←neg_mul,euc_mul,unitary_euc_norm _ hn,
    show Matrix.toEuclideanLin (B.map star) (rowEuc f)=cvec (Matrix.toEuclideanLin B (cvec (rowEuc f))) by
      rw [conjugate_matrix_vector,cvec_square],conjugate_norm,
    normal_euc_norm B (inverse_height_normal β U h hu c),row_inverse_dual_norm]
theorem height_charge_right (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (c:ℝ):
    (-charge:Op n)*(heightProjection U c)ᵀ=heightProjection U c*(-charge) := by
  let E:=heightProjection U c
  have hE:Eᵀ*charge=charge*E:=energy_mask_charge_transpose β U h _
  have hc:charge*charge (n:=n)= -1:=XuGap.OriginalMeasure.Occupied.charge_square
  calc
    _=(-charge)*Eᵀ*(charge*(-charge)):=by rw [mul_neg,hc,neg_neg,mul_one]
    _=(-charge)*(Eᵀ*charge)*(-charge):=by noncomm_ring
    _=(-charge)*(charge*E)*(-charge):=by rw [hE]
    _=((-charge)*charge)*E*(-charge):=by noncomm_ring
    _=_:=by rw [neg_mul,hc,neg_neg,one_mul]
theorem actual_regular_height_two_bound (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (c:ℝ) (hc:0≤c) (hc1:c≤1)
    (u v:Slot n→ℂ) (hplus:u ᵥ*chir=u) (hminus:v ᵥ*chir= -v):
    ‖fieldWord U masslessTuning 2 ![u ᵥ*heightProjection U c,v]‖≤
      ‖vacuum U masslessTuning‖*c*physicalInverseRowNorm U c u*physicalInverseRowNorm U c v := by
  let E:=heightProjection U c
  let K:=centeredInverse U
  let B:Op n:=(overlap U)⁻¹*E
  have hEK:E*K=K*E:=(energyMask_commutes U _ K (energy_inverse_commutes β U h hu)).eq
  have hd:((v ᵥ*(K*(-charge)))⬝ᵥ(u ᵥ*E))=
      v ⬝ᵥ ((E*K)*ᵥ ((-charge)*ᵥ u)) := by
    calc
      _=(v ᵥ*(K*(-charge)))⬝ᵥ(Eᵀ*ᵥu):=by rw [Matrix.mulVec_transpose]
      _=v⬝ᵥ ((K*(-charge))*ᵥ(Eᵀ*ᵥu)) :=(Matrix.dotProduct_mulVec v (K*(-charge)) (Eᵀ*ᵥu)).symm
      _=v⬝ᵥ (((K*(-charge))*Eᵀ)*ᵥu):=by rw [Matrix.mulVec_mulVec]
      _=v⬝ᵥ ((K*((-charge)*Eᵀ))*ᵥu):=by rw [mul_assoc]
      _=v⬝ᵥ ((K*(E*(-charge)))*ᵥu):=by rw [height_charge_right β U h c]
      _=v⬝ᵥ ((E*K)*ᵥ ((-charge)*ᵥu)):=by rw [Matrix.mulVec_mulVec,←mul_assoc,hEK]
  have hinner:((v ᵥ*(K*(-charge)))⬝ᵥ(u ᵥ*E))=
      ⟪cvec (rowEuc v),Matrix.toEuclideanLin (E*K) (Matrix.toEuclideanLin (-charge) (rowEuc u))⟫_ℂ := by
    rw [hd]
    have he:rowEuc ((E*K)*ᵥ((-charge)*ᵥu))=Matrix.toEuclideanLin (E*K) (Matrix.toEuclideanLin (-charge) (rowEuc u)):=by
      ext i
      rfl
    rw [←he,row_euc_dot]
  rw [actual_height_opposite_word β U h hu c u v hplus hminus,norm_mul]
  change ‖(v ᵥ*(K*(-charge)))⬝ᵥ(u ᵥ*E)‖*‖vacuum U masslessTuning‖≤_
  rw [hinner]
  have hb:=actual_height_bilinear_bound β U h hu c hc hc1 (cvec (rowEuc v)) (Matrix.toEuclideanLin (-charge) (rowEuc u))
  have hs:star ((overlap U)⁻¹)*E=star B:=by
    have hEs:star E=E:=energyMask_selfadjoint U _
    have hET:E*(overlap U)⁻¹=(overlap U)⁻¹*E:=by
      rw [show (overlap U)⁻¹=K+1 by dsimp [K,centeredInverse]; abel,mul_add,add_mul,hEK,mul_one,one_mul]
    have hh:=congrArg star hET
    rw [star_mul,star_mul,hEs] at hh
    change star ((overlap U)⁻¹)*E=star ((overlap U)⁻¹*E)
    rw [star_mul,hEs,hh]
  change _ ≤ c * ‖Matrix.toEuclideanLin (star ((overlap U)⁻¹)*E) (cvec (rowEuc v))‖ *
    ‖Matrix.toEuclideanLin (star ((overlap U)⁻¹)*E) (Matrix.toEuclideanLin (-charge) (rowEuc u))‖ at hb
  rw [hs,row_inverse_dual_norm,charge_partner_inverse_norm β U h hu c u] at hb
  calc
    _≤(c*physicalInverseRowNorm U c v*physicalInverseRowNorm U c u)*‖vacuum U masslessTuning‖:=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _=_:=by ring
#print axioms charge_partner_inverse_norm
#print axioms height_charge_right
#print axioms actual_regular_height_two_bound
end
end XuGap.ActualD01OriginalHeightBound
