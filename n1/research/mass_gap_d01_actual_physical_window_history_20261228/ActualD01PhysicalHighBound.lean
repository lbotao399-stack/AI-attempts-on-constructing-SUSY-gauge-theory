import XuGap.ActualD01PhysicalWindowSplit
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01PhysicalHighBound
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace BigOperators
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection
open ActualD01PhysicalWindowSplit ActualD01PositiveFilterTrace ActualD01PhysicalRowNorm
open ActualD01OriginalTwoSource ActualD01SpectralCharge ActualD01SingularOpposite
open ActualU1PolaritySpectralU01 ActualU2NativeQuaternionicBasis ActualD01HeightSourceBound
open XuGap.OriginalMeasure
variable {n:ℕ} [NeZero n]
/-- The full inverse on the positive high mask has no inverse-growth loss except the exact cutoff. -/
theorem high_inverse_norm (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (q:ℝ) (hq:0<q):
    ‖(overlap U)⁻¹*highProjection U q‖≤q⁻¹ := by
  let T:Op n:=(overlap U)⁻¹
  let E:=highProjection U q
  let V:=energyFrame U
  let d:Slot n→ℝ:=fun i=>if q^2<energyEigen U i then 1 else 0
  have hE:E=spec V d:=by unfold E highProjection energyMask V d; funext i; by_cases hi:q^2<energyEigen U i <;> simp [hi]
  have hEs:star E=E:=energyMask_selfadjoint U _
  have hT:star T*T=spec V (fun i=>(energyEigen U i)⁻¹):=by
    rw [←actual_centered_positive_inverse_energy β U h hu]
    exact actual_inverse_energy_spectral β U h hu
  have hs:star (T*E)*(T*E)=spec V (fun i=>if q^2<energyEigen U i then (energyEigen U i)⁻¹ else 0) := by
    rw [star_mul,hEs,show E*star T*(T*E)=E*(star T*T)*E by noncomm_ring,hT,hE,
      spec_mul _ (energyFrame_unitary_left U),spec_mul _ (energyFrame_unitary_left U)]
    apply congrArg (spec V)
    funext i
    by_cases hi:q^2<energyEigen U i <;> simp [d,hi,Pi.mul_apply]
  let e:Slot n→ℝ:=fun i=>if q^2<energyEigen U i then (energyEigen U i)⁻¹ else 0
  have hd:∀ i,‖(e i:ℂ)‖≤(q⁻¹)^2:=by
    intro i
    by_cases hi:q^2<energyEigen U i
    · have hp:0<energyEigen U i:=energy_eigen_positive β U h hu i
      simp only [e,if_pos hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hq) hi.le
    · simp [e,hi,sq_nonneg]
  have hV:‖V‖=1:=ActualU1MatrixSpectralU01.unitary_norm V (energyFrame_unitary_left U)
  have hdiag:‖Matrix.diagonal (fun i=>(e i:ℂ))‖≤(q⁻¹)^2:=
    ActualU1MatrixSpectralU01.diagonal_norm_le _ _ (sq_nonneg _) hd
  have hspec:‖spec V e‖≤(q⁻¹)^2:=by
    unfold spec
    calc
      _≤‖V*Matrix.diagonal (fun i=>(e i:ℂ))‖*‖star V‖:=norm_mul_le _ _
      _≤(‖V‖*(q⁻¹)^2)*‖star V‖:=mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))) (norm_nonneg _)
      _=_:=by rw [norm_star,hV,one_mul,mul_one]
  have he:=Matrix.l2_opNorm_conjTranspose_mul_self (T*E)
  change ‖star (T*E)*(T*E)‖=‖T*E‖*‖T*E‖ at he
  rw [hs] at he
  change ‖spec V e‖=‖T*E‖*‖T*E‖ at he
  change ‖T*E‖≤q⁻¹
  nlinarith [norm_nonneg (T*E),inv_nonneg.mpr hq.le]
theorem high_charge_right (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (q:ℝ):
    (-charge:Op n)*(highProjection U q)ᵀ=highProjection U q*(-charge) := by
  let E:=highProjection U q
  have hE:Eᵀ*charge=charge*E:=energy_mask_charge_transpose β U h _
  have hc:charge*charge (n:=n)= -1:=XuGap.OriginalMeasure.Occupied.charge_square
  calc
    _=(-charge)*Eᵀ*(charge*(-charge)):=by rw [mul_neg,hc,neg_neg,mul_one]
    _=(-charge)*(Eᵀ*charge)*(-charge):=by noncomm_ring
    _=(-charge)*(charge*E)*(-charge):=by rw [hE]
    _=((-charge)*charge)*E*(-charge):=by noncomm_ring
    _=_:=by rw [neg_mul,hc,neg_neg,one_mul]
theorem original_regular_high_word_bound (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (q:ℝ) (hq:0<q) (f g:Slot n→ℂ):
    ‖fieldWord U masslessTuning 2 ![f ᵥ* highProjection U q,g]‖≤
      ‖vacuum U masslessTuning‖*(q⁻¹*‖rowEuc f‖*‖rowEuc g‖) := by
  let T:Op n:=(overlap U)⁻¹
  let E:=highProjection U q
  have hd:((g ᵥ*(T*(-charge)))⬝ᵥ(f ᵥ*E))=g⬝ᵥ((T*E)*ᵥ((-charge)*ᵥf)):=by
    calc
      _=(g ᵥ*(T*(-charge)))⬝ᵥ(Eᵀ*ᵥf):=by rw [Matrix.mulVec_transpose]
      _=g⬝ᵥ((T*(-charge))*ᵥ(Eᵀ*ᵥf)):=(Matrix.dotProduct_mulVec g (T*(-charge)) (Eᵀ*ᵥf)).symm
      _=g⬝ᵥ(((T*(-charge))*Eᵀ)*ᵥf):=by rw [Matrix.mulVec_mulVec]
      _=g⬝ᵥ((T*((-charge)*Eᵀ))*ᵥf):=by rw [mul_assoc]
      _=g⬝ᵥ((T*(E*(-charge)))*ᵥf):=by rw [high_charge_right β U h q]
      _=_:=by rw [Matrix.mulVec_mulVec,mul_assoc]
  have hi:(g⬝ᵥ((T*E)*ᵥ((-charge)*ᵥf)))=
      ⟪cvec (rowEuc g),Matrix.toEuclideanLin (T*E) (Matrix.toEuclideanLin (-charge) (rowEuc f))⟫_ℂ:=by
    have he:rowEuc ((T*E)*ᵥ((-charge)*ᵥf))=Matrix.toEuclideanLin (T*E) (Matrix.toEuclideanLin (-charge) (rowEuc f)):=by ext i; rfl
    rw [←he,row_euc_dot]
  have hc:star (-charge:Op n)*(-charge)=1:=by rw [star_neg,neg_mul,mul_neg,neg_neg,charge_unitarity]
  rw [original_two_word β U h hu,norm_mul]
  change ‖(g ᵥ*(T*(-charge)))⬝ᵥ(f ᵥ*E)‖*‖vacuum U masslessTuning‖≤_
  rw [hd,hi]
  have hnorm:‖Matrix.toEuclideanLin (T*E) (Matrix.toEuclideanLin (-charge) (rowEuc f))‖≤q⁻¹*‖rowEuc f‖:=by
    calc
      _≤‖T*E‖*‖Matrix.toEuclideanLin (-charge) (rowEuc f)‖:=Matrix.l2_opNorm_mulVec _ _
      _≤q⁻¹*‖rowEuc f‖:=by rw [unitary_euc_norm _ hc]; exact mul_le_mul_of_nonneg_right (high_inverse_norm β U h hu q hq) (norm_nonneg _)
  calc
    _≤(‖cvec (rowEuc g)‖*‖Matrix.toEuclideanLin (T*E) (Matrix.toEuclideanLin (-charge) (rowEuc f))‖)*‖vacuum U masslessTuning‖:=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _≤(‖rowEuc g‖*(q⁻¹*‖rowEuc f‖))*‖vacuum U masslessTuning‖:=by rw [conjugate_norm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)) (norm_nonneg _)
    _=_:=by ring
#print axioms high_inverse_norm
#print axioms high_charge_right
#print axioms original_regular_high_word_bound
end
end XuGap.ActualD01PhysicalHighBound
