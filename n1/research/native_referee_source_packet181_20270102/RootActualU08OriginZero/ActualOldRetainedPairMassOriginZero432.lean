import ActualOldRetainedPairCenteredMass432
import B7ActualOldOriginalAPMasslessContactZero432
import B7ActualOldOrderedWordSourceBasis432

/-! Exact original same-chirality centered pair vanishes at the massless
endpoint on the regular and >=4-kernel strata. The actual index exclusion
of the remaining rank-two stratum is kept explicit. -/
noncomputable section
set_option maxHeartbeats 600000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
open XuGap.ActualU2AdmittedSkew XuGap.ActualU2VacuumSign B7ActualOldOrderedWordGauge
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem oldRetainedChargeCommutes432 :
    chir (n:=n)*(-(charge:Op n))=(-charge)*chir:=by
  simp only [charge_eq,neg_mul,neg_neg]
  rw [←mul_assoc,chir_J_commute]

theorem oldRetainedCenteredOdd432 (U:Config n)(β:ℝ)(hA:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)):
    let R:Op n:=(overlap U)⁻¹
    chir*(R-1)*chir= -(R-1):=by
  intro R
  have hg:star R=chir*R*chir:=actual_inverse_gamma (overlap U) hu (actual_overlap_star β U hA)
  have hi:=actual_inverse_energy_circle (overlap U) 0 hu (by
    simpa [massive] using actual_massive_circle_generic (overlap U) 0 (actual_overlap_circle β U hA))
  have hR:R+star R=(2:ℂ) • (1:Op n):=by simpa using hi
  calc
    chir*(R-1)*chir=chir*R*chir-1:=by
      rw [mul_sub,sub_mul,mul_one,actual_chir_sq]
    _=star R-1:=by rw [hg]
    _= -(R-1):=by
      rw [neg_sub]
      have hh:(2:ℂ) • (1:Op n)=1+1:=by module
      rw [hh] at hR
      calc
        star R-1=(R+star R)-(R+1):=by abel
        _=1-R:=by rw [hR]; abel

theorem oldRetainedSameChiralZero432 (K:Op n)(σ:ℂ)(f g:Slot n→ℂ)
    (hK:chir*K*chir= -K)(hσ:σ*σ=1)
    (hf:f ᵥ* chir=σ • f)(hg:g ᵥ* chir=σ • g):
    f⬝ᵥ((K*(-(charge:Op n)))*ᵥg)=0:=by
  let M:Op n:=K*(-charge)
  have hM:chir*M*chir= -M:=by
    unfold M
    calc
      chir*(K*(-(charge:Op n)))*chir=(chir*K*chir)*(-charge):=by
        rw [←mul_assoc chir K (-charge),mul_assoc (chir*K),←oldRetainedChargeCommutes432,←mul_assoc]
      _= -(K*(-charge)):=by rw [hK,neg_mul]
  have hg':chir*ᵥg=σ • g:=by
    rw [←Matrix.vecMul_transpose,chir_transpose,hg]
  have hv:(f ᵥ* M)⬝ᵥg=(f ᵥ* (chir*M*chir))⬝ᵥg * (σ*σ):=by
    have he:(f ᵥ* (chir*M*chir))⬝ᵥg=
        (σ*σ)*((f ᵥ* M)⬝ᵥg):=by
      calc
        _=((f ᵥ* chir) ᵥ* M)⬝ᵥ(chir*ᵥg):=by
          rw [←Matrix.vecMul_vecMul,←Matrix.vecMul_vecMul,←Matrix.dotProduct_mulVec]
        _=_:=by
          rw [hf,hg']
          simp only [Matrix.smul_vecMul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
          ring
    rw [he,hσ,one_mul,mul_one]
  rw [hM,Matrix.vecMul_neg,neg_dotProduct,hσ,mul_one] at hv
  change f⬝ᵥ(M*ᵥg)=0
  rw [Matrix.dotProduct_mulVec]
  linear_combination hv/2

theorem actualOldRetainedRegularOriginZero432 (U:Config n)(β:ℝ)(f g:Slot n→ℂ)(σ:ℂ)
    (hA:gaugeDensity β U≠0)(hu:IsUnit (overlap U))(hσ:σ*σ=1)
    (hf:f ᵥ* chir=σ • f)(hg:g ᵥ* chir=σ • g):
    actualOldRawRetainedPairMass432 U f g 0=
      oldRetainedPairContact432 f g*oldMassVacComplex (overlap U) 0:=by
  have hM:IsUnit (massive U 0):=by rw [show massive U 0=overlap U from massive_zero U];exact hu
  have huC:IsUnit (majoranaMatrix U 0):=actual_charge_isUnit.mul hM
  have hs:=actual_majorana_skew β U hA 0
  have hw:fieldWord U 0 2 ![g,f]=(f⬝ᵥ((majoranaMatrix U 0)⁻¹*ᵥg))*vacuum U 0:=by
    unfold fieldWord vacuum
    exact actual_ordered_fieldWord_two _ hs huC g f
  have hInv:(majoranaMatrix U 0)⁻¹=(overlap U)⁻¹*(-(charge:Op n)):=by
    unfold majoranaMatrix
    rw [Matrix.mul_inv_rev,actual_charge_inv_transpose,charge_transpose,
      show massive U 0=overlap U from massive_zero U]
  have hK:=oldRetainedCenteredOdd432 U β hA hu
  have hz:=oldRetainedSameChiralZero432 ((overlap U)⁻¹-1) σ f g hK hσ hf hg
  rw [sub_mul,one_mul,Matrix.sub_mulVec,dotProduct_sub] at hz
  have he : f⬝ᵥ(((overlap U)⁻¹*(-(charge:Op n)))*ᵥg)=oldRetainedPairContact432 f g:=by
    exact sub_eq_zero.mp hz
  rw [show (0:ℂ)=(0:ℝ) by norm_num,actualOldRawRetainedPairMassReal432,oldMassVac_actual_A,hw,hInv]
  exact congrArg (fun z:ℂ=>z*vacuum U 0) he

theorem actualOldRetainedFourKernelOriginZero432 (g0:Geometry)(U:Config g0.n)(β:ℝ)
    (f g:Slot g0.n→ℂ)(hA:gaugeDensity β U≠0)
    (hk:4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)):
    actualOldRawRetainedPairMass432 U f g 0=
      oldRetainedPairContact432 f g*oldMassVacComplex (overlap U) 0:=by
  rw [show (0:ℂ)=(0:ℝ) by norm_num,actualOldRawRetainedPairMassReal432,oldMassVac_actual_A,
    actual_A_massless_kernel_vac_zero U β hA hk,mul_zero]
  unfold fieldWord
  rw [actual_orderedWord_expand_source_basis]
  apply Finset.sum_eq_zero
  intro u hu
  have hEq: basisRows (slotCount g0.n) 2 u=
      (fun j i=>(![basisField ((slotOrder g0.n).symm (u 0)),basisField ((slotOrder g0.n).symm (u 1))]:
        Fin 2→Slot g0.n→ℂ) j ((slotOrder g0.n).symm i)):=by
    funext j i
    fin_cases j <;> simp [basisRows,basisField,Equiv.symm_apply_eq]
  rw [hEq]
  change _ * fieldWord U 0 2 ![basisField ((slotOrder g0.n).symm (u 0)),basisField ((slotOrder g0.n).symm (u 1))]=0
  rw [actual_A_four_kernel_twoWord_zero g0 β U ((slotOrder g0.n).symm (u 1)) ((slotOrder g0.n).symm (u 0)) hA hk,mul_zero]

theorem actualOldRetainedOriginZero432 (g0:Geometry)(U:Config g0.n)(β:ℝ)
    (f g:Slot g0.n→ℂ)(σ:ℂ)(hA:gaugeDensity β U≠0)
    (hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hg:g ᵥ* chir=σ • g)
    (hsector:IsUnit (overlap U) ∨ 4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)):
    actualOldRawRetainedPairMass432 U f g 0=
      oldRetainedPairContact432 f g*oldMassVacComplex (overlap U) 0:=by
  rcases hsector with h|h
  · exact actualOldRetainedRegularOriginZero432 U β f g σ hA h hσ hf hg
  · exact actualOldRetainedFourKernelOriginZero432 g0 U β f g hA h
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldRetainedCenteredOdd432
#print axioms B7ActualOldOriginalObsGauge.oldRetainedSameChiralZero432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedRegularOriginZero432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedFourKernelOriginZero432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedOriginZero432
