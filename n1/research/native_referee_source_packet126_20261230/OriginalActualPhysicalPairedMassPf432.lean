import OriginalActualEffectiveMassGram432

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge OriginalActualPairedGram432
noncomputable section
variable {n:ℕ}[NeZero n] {r:ℕ}

omit [NeZero n] in
/-- Actual original spin-J physical pairs satisfy the same rectangular
quaternionic relation as the selected spectral doubled rows. -/
theorem actualPhysicalPartnerQ (F:Matrix (Fin r) (Slot n) ℂ)
    (hreal:(liftSpin spinJ:Op n).map star=liftSpin spinJ)
    (hsquare:(liftSpin spinJ:Op n)*(liftSpin spinJ:Op n)= -1):
    physicalPartnerRows F*(liftSpin spinJ:Op n)=Jstd r*(physicalPartnerRows F).map star:=by
  classical
  have he:(F.map star)*(liftSpin spinJ:Op n)*(liftSpin spinJ:Op n)= -(F.map star):=by
    rw [Matrix.mul_assoc,hsquare,Matrix.mul_neg,Matrix.mul_one]
  have hr:∀ x y : Slot n, (starRingEnd ℂ) ((liftSpin spinJ:Op n) x y)=(liftSpin spinJ:Op n) x y:=by
    intro x y
    simpa only [Complex.star_def,Matrix.map_apply] using congrArg (fun X:Op n=>X x y) hreal
  ext ⟨i,b⟩ j
  cases b
  · simp [physicalPartnerRows,Jstd,Paper.pairing,Matrix.mul_apply,Fintype.sum_prod_type,
      hr]
  · have hh:(physicalPartnerRows F*(liftSpin spinJ:Op n)) (i,true) j=
        ((F.map star)*(liftSpin spinJ:Op n)*(liftSpin spinJ:Op n)) i j:=by
      simp [physicalPartnerRows,Matrix.mul_apply]
    rw [hh,he]
    simp [physicalPartnerRows,Jstd,Paper.pairing,Matrix.mul_apply,Fintype.sum_prod_type]

/-- Normalized original author paired Pfaffian is homogeneous in the
actual external half-degree. The physical mass factor therefore appears
exactly once per pair, independently of rank or zero modes. -/
theorem actualPairedPfScale (A:QMat r)(c:ℂ):
    pairedPf (c • A)=c^r*pairedPf A:=by
  classical
  unfold pairedPf
  have h:Paper.pfaffian (Equiv.refl (PIndex r)) (c • A)=
      c^r*Paper.pfaffian (Equiv.refl (PIndex r)) A:=by
    unfold Paper.pfaffian
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h,mul_div_assoc]

/-- On a genuine same-Weyl family, the actual original physical skew
Pfaffian equals the signed mass^r factor times the complete positive
squared-K physical Gram Pfaffian. This is the exact source normalization,
before the one original vacuum/density is attached. -/
theorem actualPhysicalPairedMassPf (U:Config n)(m:ℝ)
    (F:Matrix (Fin r) (Slot n) ℂ)(s:ℂ)
    (hs:star s=s)(hs2:s*s=1)
    (hF:physicalPartnerRows F*(chir:Op n)=s • physicalPartnerRows F)
    (hchir:(chir:Op n)ᴴ=chir)
    (hKchir:(chir:Op n)*actualEffectiveK U m*chir=(actualEffectiveK U m)ᴴ)
    (hGW:(overlap U)ᴴ+overlap U=(2:ℂ) • ((overlap U)ᴴ*overlap U))
    (hM:IsUnit (massive U m).det)
    (hJreal:(liftSpin spinJ:Op n).map star=liftSpin spinJ)
    (hJsquare:(liftSpin spinJ:Op n)*(liftSpin spinJ:Op n)= -1)
    (hJtranspose:(liftSpin spinJ:Op n)ᵀ= -(liftSpin spinJ:Op n))
    (hcharge:(charge:Op n)⁻¹=chir*liftSpin spinJ):
    pairedPf (physicalPartnerRows F*originalCenteredCov U m*(physicalPartnerRows F)ᵀ)=
      (s*(m:ℂ))^r*
      pairedPf (physicalPartnerRows F*((actualEffectiveK U m)ᴴ*actualEffectiveK U m)*(physicalPartnerRows F)ᴴ*Jstd r):=by
  let W:=physicalPartnerRows F
  let K:=actualEffectiveK U m
  have hF':W*(chir:Op n)=s • W:=hF
  have hFstar:(chir:Op n)*Wᴴ=s • Wᴴ:=by
    calc
      _=(W*(chir:Op n))ᴴ:=by rw [Matrix.conjTranspose_mul,hchir]
      _=(s • W)ᴴ:=congrArg (fun X:Matrix (PIndex r) (Slot n) ℂ=>Xᴴ) hF'
      _=_:=by rw [Matrix.conjTranspose_smul,hs]
  have hWQ:=actualPhysicalPartnerQ F hJreal hJsquare
  have hJW:=congrArg (fun X:Matrix (PIndex r) (Slot n) ℂ=>Xᵀ) hWQ
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hJtranspose,actualJ_transpose,Matrix.neg_mul,Matrix.mul_neg,neg_inj] at hJW
  change (liftSpin spinJ:Op n)*Wᵀ=Wᴴ*Jstd r at hJW
  have hC:originalCenteredCov U m=K*chir*(liftSpin spinJ:Op n):=by
    change (1-overlap U)*(massive U m)⁻¹*(charge:Op n)⁻¹=K*chir*(liftSpin spinJ:Op n)
    rw [hcharge]
    unfold K actualEffectiveK
    simp only [Matrix.mul_assoc]
  have hMass:W*K*Wᴴ=(m:ℂ) • (W*(Kᴴ*K)*Wᴴ):=
    actualEffectiveSameChirality U m F s hs hs2 hF hchir hKchir hGW hM
  change pairedPf (W*originalCenteredCov U m*Wᵀ) = _
  rw [hC]
  have hPhysical:W*(K*chir*(liftSpin spinJ:Op n))*Wᵀ=
      (s*(m:ℂ)) • (W*(Kᴴ*K)*Wᴴ*Jstd r):=by
    calc
      _=W*(K*((chir:Op n)*((liftSpin spinJ:Op n)*Wᵀ))):=by simp only [Matrix.mul_assoc]
      _=W*(K*((chir:Op n)*(Wᴴ*Jstd r))):=by rw [hJW]
      _=W*(K*(((chir:Op n)*Wᴴ)*Jstd r)):=by simp only [Matrix.mul_assoc]
      _=W*(K*((s • Wᴴ)*Jstd r)):=by rw [hFstar]
      _=s • (W*K*Wᴴ*Jstd r):=by simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
      _=_:=by rw [hMass,Matrix.smul_mul,smul_smul]
  rw [hPhysical,actualPairedPfScale]

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPhysicalPartnerQ
#print axioms ActualU08RosterHeightCap432.actualPairedPfScale
#print axioms ActualU08RosterHeightCap432.actualPhysicalPairedMassPf
