import Step05ActualHardOneBianchiSymmetricFactor432
import Step05ActualHardFullStrongGram432

/-! Exact actual hard L′ adjusted defect and closed transfer.
Uses true A=hardAltMetric=L^sharp L, actual F factor, and the
original Q1 physical relative range. No new hard primitive. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHardLprimeAdjoint432 (p:HistMomentum)
    (hA:((hardAltMetric (-p))⁻¹)ᵀ=(hardAltMetric p)⁻¹):
    (actualHardLprime (-p))ᵀ=
      (hardLsymbol (-p))ᵀ-histDnextStar 2 p*
        actualHardOneBianchiPrimitive p*(hardAltMetric p)⁻¹*(hardLsymbol (-p))ᵀ:=by
  unfold actualHardLprime
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,neg_neg,hA,
    histDnextStar]
  noncomm_ring

theorem actualHardAdjustedDefectFactor432 (p:HistMomentum)
    (hAunit:IsUnit (hardAltMetric p))
    (hA:((hardAltMetric (-p))⁻¹)ᵀ=(hardAltMetric p)⁻¹)
    (hF:histDnextStar 2 p*actualHardOneBianchiPrimitive p+
      (actualHardOneBianchiPrimitive (-p))ᵀ*histDnext 2 p=actualHardDeltaMetric p):
    actualHardAdjustedDefect p=histDnextStar 2 p*actualHardOneBianchiPrimitive p*
      (hardAltMetric p)⁻¹*(actualHardOneBianchiPrimitive (-p))ᵀ*histDnext 2 p:=by
  let A:=hardAltMetric p
  let H:=actualRegularHsymbol actualHardTwoPoleSplit p
  let L:=hardLsymbol p
  let Ls:=(hardLsymbol (-p))ᵀ
  let F:=actualHardOneBianchiPrimitive p
  let Fs:=(actualHardOneBianchiPrimitive (-p))ᵀ
  let D:=histDnext 2 p
  let Ds:=histDnextStar 2 p
  have hAL:Ls*L=A:=rfl
  have hAi:A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAunit)
  have hiA:A⁻¹*A=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAunit)
  unfold actualHardAdjustedDefect
  rw [actualHardLprimeAdjoint432 p hA]
  change (Ls-Ds*F*A⁻¹*Ls)*(L-L*A⁻¹*Fs*D)-H=Ds*F*A⁻¹*Fs*D
  calc
    _=Ls*L-Ls*L*A⁻¹*Fs*D-Ds*F*A⁻¹*(Ls*L)+
      Ds*F*A⁻¹*(Ls*L)*A⁻¹*Fs*D-H:=by noncomm_ring
    _=A-Fs*D-Ds*F+Ds*F*A⁻¹*Fs*D-H:=by
      rw [hAL]
      have h1:A*A⁻¹*Fs*D=Fs*D:=by rw [hAi,Matrix.one_mul]
      have h2:Ds*F*A⁻¹*A=Ds*F:=by
        rw [show Ds*F*A⁻¹*A=Ds*F*(A⁻¹*A) by noncomm_ring,hiA,Matrix.mul_one]
      rw [h1,h2]
    _=(A-H)-(Ds*F+Fs*D)+Ds*F*A⁻¹*Fs*D:=by noncomm_ring
    _=_:=by
      change Ds*F+Fs*D=A-H at hF
      rw [hF,sub_self,zero_add]

/-- Actual adjusted L′ remains in the true relative orthogonal
range. Its transpose on d_f a gives H d Q1 a on every raw a,
not just a selected closed direction. -/
theorem actualHardLprimePhysicalTransfer432 (p:HistMomentum)
    (hAunit:IsUnit (hardAltMetric p))
    (hA:((hardAltMetric (-p))⁻¹)ᵀ=(hardAltMetric p)⁻¹)
    (hF:histDnextStar 2 p*actualHardOneBianchiPrimitive p+
      (actualHardOneBianchiPrimitive (-p))ᵀ*histDnext 2 p=actualHardDeltaMetric p)
    (hClosed:histDnext 2 p*histD1 p=0)
    (hRel:(hardLsymbol (-p))ᵀ*hardFineD1 p=
      hardAltMetric p*histD1 p*hardQ1):
    (actualHardLprime (-p))ᵀ*hardFineD1 p=
      actualRegularHsymbol actualHardTwoPoleSplit p*histD1 p*hardQ1:=by
  let A:=hardAltMetric p
  let H:=actualRegularHsymbol actualHardTwoPoleSplit p
  let F:=actualHardOneBianchiPrimitive p
  let Fs:=(actualHardOneBianchiPrimitive (-p))ᵀ
  let D:=histDnext 2 p
  let Ds:=histDnextStar 2 p
  have hiA:A⁻¹*A=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAunit)
  rw [actualHardLprimeAdjoint432 p hA]
  rw [Matrix.sub_mul]
  have h2:Ds*F*A⁻¹*(hardLsymbol (-p))ᵀ*hardFineD1 p=
      Ds*F*histD1 p*hardQ1:=by
    calc
      _=Ds*F*A⁻¹*((hardLsymbol (-p))ᵀ*hardFineD1 p):=by noncomm_ring
      _=Ds*F*(A⁻¹*A)*histD1 p*hardQ1:=by rw [hRel];noncomm_ring
      _=_:=by rw [hiA,Matrix.mul_one]
  change (hardLsymbol (-p))ᵀ*hardFineD1 p-
    Ds*F*A⁻¹*(hardLsymbol (-p))ᵀ*hardFineD1 p=_
  rw [h2,hRel]
  change Ds*F+Fs*D=A-H at hF
  have hc:Fs*D*histD1 p*hardQ1=0:=by rw [Matrix.mul_assoc Fs,hClosed,Matrix.mul_zero,Matrix.zero_mul]
  calc
    _=(A-H)*histD1 p*hardQ1-Ds*F*histD1 p*hardQ1+H*histD1 p*hardQ1:=by noncomm_ring
    _=_:=by rw [←hF];simp only [Matrix.add_mul,hc,add_zero];abel

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardAdjustedDefectFactor432
#print axioms Step17Source.Occupied.HardTwo.actualHardLprimePhysicalTransfer432
