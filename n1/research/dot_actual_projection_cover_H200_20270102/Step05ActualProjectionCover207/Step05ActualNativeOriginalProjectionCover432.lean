import Step05ActualNativePhysicalComplexCoverAbs432
import Step05ActualNativePhysicalComplexFourierHasSum432
import ActualOldOrdinaryProjectionUniformStrip432
import ActualOldOrdinaryProjectionUniformSeam432

/-! Actual regular original occupied spin projection on the literal
physical box and its complex coefficient cover. All analytic/side
seams are the already checked original variable-spin history
sources, before any physical torus period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex Set
open scoped BigOperators
set_option maxHeartbeats 1000000

def rawTopNativeOriginalProjectionCoverCoeff432(steps:List ActualOrdinaryHistoryStep)(i j:Fin 4)(z:LiftVector):ℂ:=
  actualPhysicalScalarComplexCoeff432 (fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 steps (fun a=>(p a:ℂ)) i j) z

theorem rawTopNativeOriginalProjectionCover432(J:ℕ):
    ∃η B:ℝ,0<η∧0<B∧∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      1<actualOldOrdinarySpinWidthLiteral432 (s::tail)→∀i j:Fin 4,
      (∀z:LiftVector,‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖≤
        B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
      Summable (fun z:LiftVector=>‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖)∧
      ∀p:ActualPhysicalClosedMomentum432,
        HasSum (fun z:LiftVector=>rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z*
          Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
          (actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) (fun a=>(p.val a:ℂ)) i j):=by
  obtain ⟨w,B,hw,hB,hStrip⟩:=actualOldOrdinaryProjectionUniformStrip432 J
  obtain ⟨v,hv,hSeam⟩:=actualOldOrdinaryProjectionUniformSeam432 J
  let η:=min (w/2) v
  have hη:0<η:=lt_min (by positivity) hv
  have hηw:η<w:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηv:η≤v:=min_le_right _ _
  refine ⟨η,B,hη,hB,?_⟩
  intro s tail hJ hAd hm hodd hM i j
  let f:HistMomentum→ℂ:=fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j
  let g:Momentum→ℂ:=fun p=>f (fun a=>(p a:ℂ))
  have hA:DifferentiableOn ℂ f (actualHistoryComplexBox432 w):=(hStrip s tail hJ hAd hm hodd i j).1
  have hCap:∀p∈actualHistoryComplexBox432 w,‖f p‖≤B:=(hStrip s tail hJ hAd hm hodd i j).2
  have hS:∀p:HistMomentum,∀a:Fin 4,(p a).re= -Real.pi→(∀k,|(p k).re|≤Real.pi)→
      (∀k,|(p k).im|≤η)→f (actualHistoryMomentumTranslate432 p (Pi.single a 1))=f p:=by
    intro p a ha hx hy
    exact congrFun (congrFun (hSeam s tail hJ hAd hm hodd hM p a ha hx (fun k=>(hy k).trans hηv)) i) j
  have hAbs:Summable (fun z:LiftVector=>‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖):=
    rawTopNativePhysicalComplexCoverAbsFromFaceBox432 f η w B hη hηw hB.le hA hS hCap
  refine ⟨rawTopNativePhysicalComplexDecayFromFaceBox432 f η w B hη hηw hB.le hA hS hCap,hAbs,?_⟩
  have hReal(p:Momentum)(hp:p∈physicalMomentumBox): (fun k=>(p k:ℂ))∈actualHistoryComplexBox432 w:=by
    intro k
    have H:=abs_le.mpr (hp k)
    simp only [Complex.ofReal_re,Complex.ofReal_im,abs_zero]
    exact ⟨H.trans_lt (by linarith),hw⟩
  have hc:ContinuousOn g physicalMomentumBox:=by
    exact hA.continuousOn.comp (continuous_pi (fun k=>Complex.continuous_ofReal.comp (continuous_apply k))).continuousOn hReal
  have hCoord:ActualPhysicalSymbolCoordSeam432 g:=by
    intro p q hp hq a hSame hAxis
    have ha:p a= -Real.pi:=by
      have hp':=hp a
      have hq':=hq a
      linarith [hp'.1,hq'.2]
    have hT:actualHistoryMomentumTranslate432 (fun k=>(p k:ℂ)) (Pi.single a 1)=
      (fun k=>(q k:ℂ)):=by
      funext k
      by_cases hk:k=a
      · subst k;simp [actualHistoryMomentumTranslate432,hAxis]
      · simp [actualHistoryMomentumTranslate432,Pi.single_eq_of_ne hk,hSame k hk]
    have h:=hS (fun k=>(p k:ℂ)) a (by simpa using ha)
      (fun k=>by simpa using abs_le.mpr (hp k)) (fun k=>by simpa using hη.le)
    rw [hT] at h
    exact h
  intro p
  exact rawTopNativePhysicalComplexFourierHasSum432 g hc hCoord hAbs p

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalProjectionCover432
