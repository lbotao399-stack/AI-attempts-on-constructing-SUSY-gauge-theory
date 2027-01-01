import ActualPhysicalFourierBoxScale432

/-! Exact literal actual ell Fourier coefficient: complex
coefficient, ordinary reality and normalized UnitAddTorus
coefficient are the SAME physical integral. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set MeasureTheory
open scoped BigOperators

def actualEllPhysicalComplexCoefficient432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (z:LiftVector)(a b:HistTwo):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*∫p in physicalMomentumBox,
    Complex.exp (-Complex.I*(dotLift p z:ℂ))*actualEllPhysicalBoxValue432 steps row a b p

theorem actualEllPhysicalComplexCoeffRealPart432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (z:LiftVector)(a b:HistTwo):
    (actualEllPhysicalComplexCoefficient432 steps row z a b).re=
      actualOrdinaryStationaryEllCoeff steps row z a b:=rfl

theorem actualPhysicalTorusCharacter432 (p:ActualPhysicalClosedMomentum432)(z:LiftVector):
    UnitAddTorus.mFourier z (actualPhysicalTorusProject432 p)=
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)):=by
  unfold UnitAddTorus.mFourier
  change (∏ i:Fin 4,AddCircle.fourier (z i) ((p.val i/(2*Real.pi):ℝ):UnitAddCircle))=_
  simp only [AddCircle.fourier_coe_apply,UnitAddCircle,Complex.ofReal_one,div_one]
  rw [←Complex.exp_sum]
  congr 1
  unfold dotLift
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [Real.pi_ne_zero] <;> ring

theorem actualPhysicalTorusCharacterNeg432 (p:ActualPhysicalClosedMomentum432)(z:LiftVector):
    UnitAddTorus.mFourier (-z) (actualPhysicalTorusProject432 p)=
      Complex.exp (-Complex.I*(dotLift p.val z:ℂ)):=by
  rw [actualPhysicalTorusCharacter432]
  congr 1
  unfold dotLift
  push_cast
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
  ring

theorem actualEllPhysicalComplexCoeffConj432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (z:LiftVector)(a b:HistTwo):
    star (actualEllPhysicalComplexCoefficient432 steps row z a b)=
      actualEllPhysicalComplexCoefficient432 steps row z a b:=by
  let g:Momentum→ℂ:=fun p=>
    Complex.exp (-Complex.I*(dotLift p z:ℂ))*actualEllPhysicalBoxValue432 steps row a b p
  have hNeg:∀p∈physicalMomentumBox,star (g p)=g (-p):=by
    intro p hp
    have hpC:(fun i=>(p i:ℂ))∈actualHistoryRealCompact432 (3*Real.pi/2):=by
      refine ⟨p,?_,rfl⟩
      constructor
      · intro i; linarith [(hp i).1,Real.pi_pos]
      · intro i; linarith [(hp i).2,Real.pi_pos]
    have hE:=actualDiagonalHistoryEllReality432 J steps hA hJ κmin hmin hκ row hRow _ hpC
    have hVal:actualEllPhysicalBoxValue432 steps row a b (-p)=star (actualEllPhysicalBoxValue432 steps row a b p):=by
      simpa [actualEllPhysicalBoxValue432,Pi.neg_apply] using congrFun (congrFun hE a) b
    unfold g
    rw [map_mul,←Complex.exp_conj,hVal]
    simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
    congr 2
    unfold dotLift
    push_cast
    simp [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  change star (((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,g p))=_
  rw [map_mul,Complex.conj_ofReal,←integral_conj]
  have hInt:(∫p in physicalMomentumBox,star (g p))=∫p in physicalMomentumBox,g (-p):=
    setIntegral_congr actualPhysicalBoxCompact432.measurableSet hNeg
  rw [hInt,actualPhysicalMomentumNegIntegral432]
  rfl

/-- Ordinary reality makes the original real coefficient exactly
the complex Fourier coefficient, not merely its absolute upper
bound. -/
theorem actualEllPhysicalComplexCoeffReal432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (z:LiftVector)(a b:HistTwo):
    actualEllPhysicalComplexCoefficient432 steps row z a b=
      (actualOrdinaryStationaryEllCoeff steps row z a b:ℂ):=by
  have hc:=actualEllPhysicalComplexCoeffConj432 J steps hA hJ κmin hmin hκ row hRow z a b
  apply Complex.ext
  · exact actualEllPhysicalComplexCoeffRealPart432 steps row z a b
  · have hi:=congrArg Complex.im hc
    simp at hi
    simpa using (show (actualEllPhysicalComplexCoefficient432 steps row z a b).im=0 by linarith)

/-- True unit-torus coefficient equals original physical complex
integral after exactly one scale change and null box faces. -/
theorem actualEllTorusCoeffPhysical432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (z:LiftVector)(a b:HistTwo):
    UnitAddTorus.mFourierCoeff
      (actualEllPhysicalTorus432 J steps hA hJ κmin hmin hκ row hRow a b) z=
      actualEllPhysicalComplexCoefficient432 steps row z a b:=by
  let f:=actualEllPhysicalTorus432 J steps hA hJ κmin hmin hκ row hRow a b
  let g:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    actualEllPhysicalBoxValue432 steps row a b p
  rw [UnitAddTorus.mFourierCoeff_eq_integral f z (fun _=>-1/2)]
  have hBox:{x:Momentum|∀i,x i∈Ioc (-1/2:ℝ) ((-1/2:ℝ)+1)}=actualUnitFourierHalfOpen432:=by
    ext x
    simp [actualUnitFourierHalfOpen432,show (-1/2:ℝ)+1=1/2 by norm_num]
  rw [hBox,actualUnitFourierHalfOpenIntegral432]
  have hEq:EqOn
      (fun x:Momentum=>UnitAddTorus.mFourier (-z) (fun i=>(x i:UnitAddCircle)) •
        f (fun i=>(x i:UnitAddCircle)))
      (fun x=>g ((2*Real.pi:ℝ) • x)) actualUnitFourierBox432:=by
    intro x hx
    have hp:(2*Real.pi:ℝ) • x∈physicalMomentumBox:=by
      have he:=actualPhysicalMomentumScalePreimage432
      exact he.symm ▸ hx
    let p:ActualPhysicalClosedMomentum432:=⟨(2*Real.pi:ℝ) • x,hp⟩
    have hProject:actualPhysicalTorusProject432 p=(fun i=>(x i:UnitAddCircle)):=by
      funext i
      unfold actualPhysicalTorusProject432 p
      simp only [Pi.smul_apply,smul_eq_mul]
      have hpi:2*Real.pi≠0:=by positivity
      rw [mul_div_cancel_left₀ _ hpi]
    rw [←hProject,actualPhysicalTorusCharacterNeg432]
    rw [actualEllPhysicalTorusRead432 J steps hA hJ κmin hmin hκ row hRow a b p]
    rfl
  rw [setIntegral_congr measurableSet_Icc hEq,
    actualPhysicalMomentumScaleIntegral432]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualEllPhysicalComplexCoeffReal432
#print axioms Step17Source.Occupied.Marked.actualEllTorusCoeffPhysical432
