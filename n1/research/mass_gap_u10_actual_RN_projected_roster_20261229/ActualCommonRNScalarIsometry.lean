import XuGap.ActualCommonRNScalarDense
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

theorem actualRNScalarGround_ker:
    LinearMap.ker (actualRNScalarEval p P)=LinearMap.ker (actualRNGroundEval (F:=F) p):=by
  ext a
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [←actualRNScalarGround_norm p P a,h,norm_zero]
  · intro h
    apply norm_eq_zero.mp
    rw [actualRNScalarGround_norm p P a,h,norm_zero]

def actualRNScalarGroundRangeEquiv:
    LinearMap.range (actualRNScalarEval p P) ≃ₗ[ℂ] LinearMap.range (actualRNGroundEval (F:=F) p):=
  (actualRNScalarEval p P).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (actualRNScalarGround_ker p P)).trans
      (actualRNGroundEval (F:=F) p).quotKerEquivRange)

theorem actualRNScalarGroundRangeEval (a:{A:Set Λ // MeasurableSet A}→₀ℂ):
    (actualRNScalarGroundRangeEquiv p P ⟨actualRNScalarEval p P a,⟨a,rfl⟩⟩:H)=actualRNGroundEval (F:=F) p a:=by
  unfold actualRNScalarGroundRangeEquiv
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearMap.quotKerEquivRange_symm_apply_image,
    show (LinearMap.ker (actualRNScalarEval p P)).mkQ a=Submodule.Quotient.mk a from rfl,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivRange_apply_mk]

def actualRNScalarGroundRangeIso:
    LinearMap.range (actualRNScalarEval p P)→ₗᵢ[ℂ]H where
  toLinearMap:=(LinearMap.range (actualRNGroundEval (F:=F) p)).subtype.comp
    (actualRNScalarGroundRangeEquiv p P).toLinearMap
  norm_map' x:=by
    obtain ⟨a,ha⟩:=x.property
    have hx:x=⟨actualRNScalarEval p P a,⟨a,rfl⟩⟩:=Subtype.ext ha.symm
    rw [hx]
    change ‖(actualRNScalarGroundRangeEquiv p P _ : H)‖=‖actualRNScalarEval p P a‖
    rw [actualRNScalarGroundRangeEval,actualRNScalarGround_norm]

theorem actualRNScalarRangeDense:
    DenseRange (⇑(LinearMap.range (actualRNScalarEval p P)).subtypeL) :=by
  have h:range (⇑(LinearMap.range (actualRNScalarEval p P)).subtypeL)=
      (↑(LinearMap.range (actualRNScalarEval p P)):Set (Lp ℂ 2 (actualCommonCenterMeasure p P))):=by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hx
      exact ⟨⟨z,hx⟩,rfl⟩
  unfold DenseRange
  rw [h]
  exact actualRNScalarEval_dense p P

/-- Scalar L² → literal original H by extending the exact norm-preserving
simple central vector map. The image is the closed ground cyclic subspace. -/
def actualRNScalarGroundMap:Lp ℂ 2 (actualCommonCenterMeasure p P)→L[ℂ]H:=
  (actualRNScalarGroundRangeIso p P).toContinuousLinearMap.extend
    (LinearMap.range (actualRNScalarEval p P)).subtypeL
    (actualRNScalarRangeDense p P)
    ((isometry_subtype_coe : Isometry (fun x:LinearMap.range (actualRNScalarEval p P)=>
      (x:Lp ℂ 2 (actualCommonCenterMeasure p P)))).isUniformInducing)

theorem actualRNScalarGroundMap_read (a:{A:Set Λ // MeasurableSet A}→₀ℂ):
    actualRNScalarGroundMap p P (actualRNScalarEval p P a)=actualRNGroundEval (F:=F) p a:=by
  unfold actualRNScalarGroundMap
  have h:=ContinuousLinearMap.extend_eq (actualRNScalarGroundRangeIso p P).toContinuousLinearMap
    (LinearMap.range (actualRNScalarEval p P)).subtypeL
    (actualRNScalarRangeDense p P)
    ((isometry_subtype_coe : Isometry (fun x:LinearMap.range (actualRNScalarEval p P)=>
      (x:Lp ℂ 2 (actualCommonCenterMeasure p P)))).isUniformInducing)
    ⟨actualRNScalarEval p P a,⟨a,rfl⟩⟩
  exact h.trans (actualRNScalarGroundRangeEval p P a)

def actualRNScalarGroundIso:Lp ℂ 2 (actualCommonCenterMeasure p P)→ₗᵢ[ℂ]H where
  toLinearMap:=(actualRNScalarGroundMap p P).toLinearMap
  norm_map' x:=by
    have hd:DenseRange (actualRNScalarEval p P):=actualRNScalarEval_dense p P
    refine hd.induction_on x ?_ ?_
    · exact isClosed_eq ((actualRNScalarGroundMap p P).continuous.norm) continuous_norm
    · intro a
      change ‖actualRNScalarGroundMap p P (actualRNScalarEval p P a)‖=_
      rw [actualRNScalarGroundMap_read,actualRNScalarGround_norm]

#print axioms XuGap.actualRNScalarGround_ker
#print axioms XuGap.actualRNScalarGroundRangeEquiv
#print axioms XuGap.actualRNScalarGroundRangeEval
#print axioms XuGap.actualRNScalarGroundMap_read
#print axioms XuGap.actualRNScalarGroundIso
end XuGap
