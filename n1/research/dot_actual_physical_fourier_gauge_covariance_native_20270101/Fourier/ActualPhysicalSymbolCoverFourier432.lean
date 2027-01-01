import ActualPhysicalTorusCharacterCore432
import ActualPhysicalContourPhaseCore432

/-! Reusable actual PHYSICAL box Fourier adapter. A0 and bare
ell supply their literal real symbol, actual local seam,
continuity, conjugate reality and true absolute cover cap. This
adapter changes neither the physical normalization nor period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Function MeasureTheory
open scoped BigOperators

def ActualPhysicalSymbolCoordSeam432 (f:Momentum→ℂ):Prop:=
    ∀p q:Momentum,p∈physicalMomentumBox→q∈physicalMomentumBox→∀i:Fin 4,
    (∀j,j≠i→q j=p j)→q i=p i+2*Real.pi→f q=f p

/-- Fiber constancy by changing the four actual closed-box
coordinates one at a time. No artificial global seam. -/
theorem actualPhysicalSymbolFiberConst432 (f:Momentum→ℂ)
    (hH:ActualPhysicalSymbolCoordSeam432 f)
    (p q:ActualPhysicalClosedMomentum432)
    (h:actualPhysicalTorusProject432 p=actualPhysicalTorusProject432 q):
    f p.val=
      f q.val:=by
  classical
  let mix:Finset (Fin 4)→Momentum:=fun S i=>if i∈S then q.val i else p.val i
  have hm:∀S,mix S∈physicalMomentumBox:=by
    intro S i
    by_cases hi:i∈S <;> simp only [mix,hi,if_true,if_false]
    · exact q.property i
    · exact p.property i
  have hAll:∀S,f (mix S)=
      f p.val:=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp [mix]
    | @insert i S hi ih=>
      have hSame:∀j,j≠i→mix (insert i S) j=mix S j:=by
        intro j hj
        simp [mix,Finset.mem_insert,hj]
      have hpI:mix S i=p.val i:=by simp [mix,hi]
      have hqI:mix (insert i S) i=q.val i:=by simp [mix]
      rcases actualPhysicalTorusFiberCoord432 p q h i with he|he|he
      · have hEq:mix (insert i S)=mix S:=by
          funext j
          by_cases hj:j=i
          · subst j; rw [hqI,hpI,he]
          · exact hSame j hj
        rw [hEq,ih]
      · rw [←ih]
        apply hH (mix S) (mix (insert i S))
          (hm _) (hm _) i hSame
        rw [hqI,hpI,he]
      · rw [←ih]
        symm
        apply hH (mix (insert i S)) (mix S)
          (hm _) (hm _) i (fun j hj=>(hSame j hj).symm)
        rw [hqI,hpI,he]
  simpa [mix] using (hAll Finset.univ).symm

def actualPhysicalSymbolTorus432 (f:Momentum→ℂ)
    (hc:ContinuousOn f physicalMomentumBox)(hH:ActualPhysicalSymbolCoordSeam432 f):
    C(UnitAddTorus (Fin 4),ℂ) where
  toFun x:=f (actualPhysicalTorusRepresentative432 x).val
  continuous_toFun:=by
    letI:CompactSpace ActualPhysicalClosedMomentum432:=isCompact_iff_compactSpace.mp actualPhysicalBoxCompact432
    have hQ:Topology.IsQuotientMap actualPhysicalTorusProject432:=
      Topology.IsQuotientMap.of_surjective_continuous actualPhysicalTorusProjectSurjective432 actualPhysicalTorusProjectContinuous432
    apply hQ.continuous_iff.mpr
    have hVal:Continuous (fun p:ActualPhysicalClosedMomentum432=>f p.val):=hc.restrict
    convert hVal using 1
    funext x
    exact (actualPhysicalSymbolFiberConst432 f hH x
      (actualPhysicalTorusRepresentative432 (actualPhysicalTorusProject432 x))
      (actualPhysicalTorusRepresentativeProject432 _).symm).symm

theorem actualPhysicalSymbolTorusRead432 (f:Momentum→ℂ)
    (hc:ContinuousOn f physicalMomentumBox)(hH:ActualPhysicalSymbolCoordSeam432 f)
    (p:ActualPhysicalClosedMomentum432):
    actualPhysicalSymbolTorus432 f hc hH (actualPhysicalTorusProject432 p)=f p.val:=
  (actualPhysicalSymbolFiberConst432 f hH p
    (actualPhysicalTorusRepresentative432 (actualPhysicalTorusProject432 p))
    (actualPhysicalTorusRepresentativeProject432 _).symm).symm

theorem actualPhysicalScalarComplexCoeffReal432 (f:Momentum→ℂ)
    (hR:∀p∈physicalMomentumBox,f (-p)=star (f p))(z:LiftVector):
    actualPhysicalScalarComplexCoeff432 f z=
      ((actualPhysicalScalarComplexCoeff432 f z).re:ℂ):=by
  let g:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*f p
  have hNeg:∀p∈physicalMomentumBox,star (g p)=g (-p):=by
    intro p hp
    unfold g
    change (starRingEnd ℂ) (Complex.exp (-Complex.I*(dotLift p z:ℂ))*f p)=_
    rw [map_mul,←Complex.exp_conj,hR p hp]
    simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
    congr 2
    unfold dotLift
    push_cast
    simp [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  have hC:star (actualPhysicalScalarComplexCoeff432 f z)=actualPhysicalScalarComplexCoeff432 f z:=by
    change star (((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,g p))=_
    change (starRingEnd ℂ) (((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,g p))=_
    rw [map_mul,Complex.conj_ofReal,←integral_conj]
    have hInt:(∫p in physicalMomentumBox,(starRingEnd ℂ) (g p))=∫p in physicalMomentumBox,g (-p):=
      setIntegral_congr_fun actualPhysicalBoxCompact432.measurableSet hNeg
    rw [hInt,actualPhysicalMomentumNegIntegral432]
    rfl
  apply Complex.ext
  · simp
  · have hi:=congrArg Complex.im hC
    simp at hi
    simpa using (show (actualPhysicalScalarComplexCoeff432 f z).im=0 by linarith)

theorem actualPhysicalSymbolTorusCoeff432 (f:Momentum→ℂ)
    (hc:ContinuousOn f physicalMomentumBox)(hH:ActualPhysicalSymbolCoordSeam432 f)
    (z:LiftVector):UnitAddTorus.mFourierCoeff
      (actualPhysicalSymbolTorus432 f hc hH) z=actualPhysicalScalarComplexCoeff432 f z:=by
  let F:=actualPhysicalSymbolTorus432 f hc hH
  let g:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    f p
  rw [UnitAddTorus.mFourierCoeff_eq_integral F z (fun _=>-1/2)]
  have hBox:{x:Momentum|∀i,x i∈Ioc (-1/2:ℝ) ((-1/2:ℝ)+1)}=actualUnitFourierHalfOpen432:=by
    ext x
    simp [actualUnitFourierHalfOpen432,show (-1/2:ℝ)+1=1/2 by norm_num]
  rw [hBox,actualUnitFourierHalfOpenIntegral432]
  have hEq:EqOn
      (fun x:Momentum=>UnitAddTorus.mFourier (-z) (fun i=>(x i:UnitAddCircle)) •
        F (fun i=>(x i:UnitAddCircle)))
      (fun x=>g ((2*Real.pi:ℝ) • x)) actualUnitFourierBox432:=by
    intro x hx
    have hp:(2*Real.pi:ℝ) • x∈physicalMomentumBox:=by
      have he:=actualPhysicalMomentumScalePreimage432
      have hx' : x ∈ (fun x:Momentum=>(2*Real.pi:ℝ) • x) ⁻¹' physicalMomentumBox := he ▸ hx
      exact hx'
    let p:ActualPhysicalClosedMomentum432:=⟨(2*Real.pi:ℝ) • x,hp⟩
    have hProject:actualPhysicalTorusProject432 p=(fun i=>(x i:UnitAddCircle)):=by
      funext i
      unfold actualPhysicalTorusProject432 p
      simp only [Pi.smul_apply,smul_eq_mul]
      have hpi:2*Real.pi≠0:=by positivity
      rw [mul_div_cancel_left₀ _ hpi]
    change UnitAddTorus.mFourier (-z) (fun i=>(x i:UnitAddCircle))•F (fun i=>(x i:UnitAddCircle))=g ((2*Real.pi:ℝ) • x)
    rw [←hProject,actualPhysicalTorusCharacterNeg432]
    rw [actualPhysicalSymbolTorusRead432 f hc hH p]
    rfl
  rw [setIntegral_congr_fun (show MeasurableSet actualUnitFourierBox432 from measurableSet_Icc) hEq,
    actualPhysicalMomentumScaleIntegral432]
  rfl

theorem actualPhysicalSymbolFourierHasSum432 (f:Momentum→ℂ)
    (hc:ContinuousOn f physicalMomentumBox)(hH:ActualPhysicalSymbolCoordSeam432 f)
    (hR:∀p∈physicalMomentumBox,f (-p)=star (f p))
    (hAbs:Summable (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432 f z).re|))
    (p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>((actualPhysicalScalarComplexCoeff432 f z).re:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ))) (f p.val):=by
  have hs:Summable (UnitAddTorus.mFourierCoeff (actualPhysicalSymbolTorus432 f hc hH)):=by
    apply Summable.of_norm
    convert hAbs using 1
    funext z
    rw [actualPhysicalSymbolTorusCoeff432 f hc hH z,actualPhysicalScalarComplexCoeffReal432 f hR z,
      Complex.norm_real]
    simp
  have h:=UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (actualPhysicalTorusProject432 p)
  rw [actualPhysicalSymbolTorusRead432 f hc hH p] at h
  convert h using 1
  funext z
  rw [smul_eq_mul,actualPhysicalSymbolTorusCoeff432 f hc hH z,actualPhysicalTorusCharacter432]
  rw [←actualPhysicalScalarComplexCoeffReal432 f hR z]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalSymbolFourierHasSum432
