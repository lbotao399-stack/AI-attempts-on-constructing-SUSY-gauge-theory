import OriginalActualPhysicalPairOrder432

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge OriginalActualPairedGram432 U08OrigOrder
noncomputable section
variable {n:ℕ}[NeZero n] {r:ℕ}

omit [NeZero n] in
/-- The literal original U01 paired occurrence list and our physical
quaternionic doubled rows have exactly the same order and spin partner. -/
theorem actualPhysicalPartnerRows_order (F:Matrix (Fin r) (Slot n) ℂ)(i:PIndex r)(x:Slot n):
    originalPairedRows (fun j y=>F j y) (pairOrder r i) x=physicalPartnerRows F i x:=by
  rcases i with ⟨j,b⟩
  cases b
  · have hj:(pairOrder r (j,false)).val/2=j.val:=by rw [pairOrder_false]; omega
    have hb:(pairOrder r (j,false)).val%2=0:=by rw [pairOrder_false]; omega
    simp [originalPairedRows,physicalPartnerRows,hj,hb]
  · have hj:(pairOrder r (j,true)).val/2=j.val:=by rw [pairOrder_true]; omega
    have hb:(pairOrder r (j,true)).val%2≠0:=by rw [pairOrder_true]; omega
    simp [originalPairedRows,physicalPartnerRows,hj,hb]

theorem actualOriginalPairedMatrix (F:Matrix (Fin r) (Slot n) ℂ)(U:Config n)(m:ℝ):
    (fun i j:Fin (2*r)=>∑ h:Slot n,∑ l:Slot n,
      originalPairedRows (fun j y=>F j y) i h * originalCenteredCov U m h l*
      originalPairedRows (fun j y=>F j y) j l)=
    (of fun i j:Fin (2*r)=>
      (physicalPartnerRows F*originalCenteredCov U m*(physicalPartnerRows F)ᵀ)
       ((pairOrder r).symm i) ((pairOrder r).symm j)) :=by
  ext i j
  have hi:∀ x:Slot n,originalPairedRows (fun j y=>F j y) i x=
        physicalPartnerRows F ((pairOrder r).symm i) x:=by
    intro x
    simpa using actualPhysicalPartnerRows_order F ((pairOrder r).symm i) x
  have hj:∀ x:Slot n,originalPairedRows (fun j y=>F j y) j x=
        physicalPartnerRows F ((pairOrder r).symm j) x:=by
    intro x
    simpa using actualPhysicalPartnerRows_order F ((pairOrder r).symm j) x
  simp only [hi,hj,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Exact positive-mass original raw paired source, after the orientation
σ^r has cancelled. The original gauge weight and one vacuum appear
literally, once; no changed normalization and no division on zeros. -/
theorem actualOriginalPairedDensityMass (U:Config n)(β m σ:ℝ)
    (F:Matrix (Fin r) (Slot n) ℂ)
    (hσ:σ*σ=1)
    (hF:physicalPartnerRows F*chir=(σ:ℂ) • physicalPartnerRows F)
    (hKchir:(chir:Op n)*actualEffectiveK U m*chir=(actualEffectiveK U m)ᴴ)
    (hGW:(overlap U)ᴴ+overlap U=(2:ℂ) • ((overlap U)ᴴ*overlap U))
    (hM:IsUnit (massive U m).det)
    (hVac:(vacuum U m).im=0):
    originalPairedDensity β m σ (fun _ j y=>F j y) U=
      gaugeDensity β U*(vacuum U m).re*m^r*
        (pairedPf (physicalPartnerRows F*((actualEffectiveK U m)ᴴ*actualEffectiveK U m)*(physicalPartnerRows F)ᴴ*Jstd r)).re:=by
  have hs:star (σ:ℂ)=(σ:ℂ):=by simp
  have hs2:(σ:ℂ)*(σ:ℂ)=1:=by exact_mod_cast hσ
  let W:=physicalPartnerRows F
  let K:=actualEffectiveK U m
  let P:=pairedPf (W*(Kᴴ*K)*Wᴴ*Jstd r)
  have hmass:=actualPhysicalPairedMassPf U m F (σ:ℂ) hs hs2 hF
    actualPhysicalChir_hermitian hKchir hGW hM actualPhysicalJ_real actualPhysicalJ_square actualPhysicalJ_transpose actualPhysicalCharge_inv
  unfold originalPairedDensity
  dsimp only
  rw [actualOriginalPairedMatrix F U m,ActualU08PhysicalRetained.actualNativeOrderedNormalization]
  change gaugeDensity β U*(((σ:ℂ)^r)*vacuum U m*pairedPf (W*originalCenteredCov U m*Wᵀ)).re=_
  rw [hmass]
  change gaugeDensity β U*(((σ:ℂ)^r)*vacuum U m*(((σ:ℂ)*(m:ℂ))^r*P)).re=_
  have hpow:(σ:ℂ)^r*((σ:ℂ)*(m:ℂ))^r=(m:ℂ)^r:=by
    rw [←mul_pow,←mul_assoc,hs2,one_mul]
  have he:((σ:ℂ)^r)*vacuum U m*(((σ:ℂ)*(m:ℂ))^r*P)=(m:ℂ)^r*vacuum U m*P:=by
    calc
      _=((σ:ℂ)^r*((σ:ℂ)*(m:ℂ))^r)*vacuum U m*P:=by ring
      _=_:=by rw [hpow]
  rw [he,←Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hVac,
    mul_zero,zero_mul,sub_zero,add_zero]
  ring

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPhysicalPartnerRows_order
#print axioms ActualU08RosterHeightCap432.actualOriginalPairedMatrix
#print axioms ActualU08RosterHeightCap432.actualOriginalPairedDensityMass
