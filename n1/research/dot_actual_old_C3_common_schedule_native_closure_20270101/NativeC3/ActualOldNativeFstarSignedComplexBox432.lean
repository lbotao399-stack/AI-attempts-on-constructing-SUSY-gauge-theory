import ActualOldSignedFstarReal432
import ActualOldNativeFstarUniformAnalytic432
import ActualHistoryExteriorSignedSharp432
import ActualHistoryLocalBoxIdentity432

/-! Actual signed cochain action is entire in p, monomial phase
and exact analytic inverse. Real Fstar covariance extends to
same thin box through genuine four-axis identity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

theorem actualOldNativeSignedMomentumAnalytic432(σ:HistSignedCoord)(p:HistMomentum):
    AnalyticAt ℂ (histSignedMomentum σ) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  exact analyticAt_const.mul (actualHistCoordAnalyticAt432 (σ.1.symm i) p)

theorem actualOldNativeSignedMomentumBox432(σ:HistSignedCoord)(w:ℝ)(p:HistMomentum)
    (hp:p∈actualHistoryComplexBox432 w):
    histSignedMomentum σ p∈actualHistoryComplexBox432 w:=by
  intro i
  by_cases h:σ.2 (σ.1.symm i)
  · simpa [histSignedMomentum,histAxisSign,h,abs_neg] using hp (σ.1.symm i)
  · simpa [histSignedMomentum,histAxisSign,h] using hp (σ.1.symm i)

theorem actualOldNativeCohomologicalActionAnalytic432(r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    AnalyticAt ℂ (histCohomologicalAction r σ) p:=by
  apply analyticAt_pi_iff.mpr;intro I
  apply analyticAt_pi_iff.mpr;intro J
  unfold histCohomologicalAction
  by_cases h:I.val=J.val.image σ.1
  · simp only [h,if_true]
    unfold histFaceSignedPhase
    apply AnalyticAt.mul analyticAt_const
    apply (actualHistoryExpAnalyticAt432 _).comp
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro i _
    by_cases hi:σ.2 i <;> simp [hi] <;> first | exact actualHistCoordAnalyticAt432 i p | exact analyticAt_const
  · simp [h]
    exact analyticAt_const

theorem actualOldNativeFstarSignedComplexBox432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (w:ℝ)(hw:0<w)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (actualOrdinaryFstar S step row) p)
    (hReal:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→∀σ:HistSignedCoord,
      actualOrdinaryFstar S step row (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
        histCohomologicalAction 2 σ p*actualOrdinaryFstar S step row p):
    ∀p∈actualHistoryComplexBox432 w,∀σ:HistSignedCoord,
      (histCohomologicalAction 2 σ p)⁻¹*actualOrdinaryFstar S step row (histSignedMomentum σ p)*
        histCohomologicalAction 2 σ p=actualOrdinaryFstar S step row p:=by
  let a:Fin 4→ℝ:=fun _=>-(Real.pi+w)
  let b:Fin 4→ℝ:=fun _=>Real.pi+w
  let F:=actualOrdinaryFstar S step row
  have hab:∀i,a i<b i:=by intro i;dsimp [a,b];linarith [Real.pi_pos]
  have hBox:actualHistoryComplexBox432 w=actualHistoryOpenRectBox432 a b w:=by
    ext p
    simp only [actualHistoryComplexBox432,actualHistoryOpenRectBox432,actualHistoryComplexRectangle432,
      Set.mem_setOf_eq,a,b,abs_lt]
    exact ⟨fun h i=>⟨(h i).1.1,(h i).1.2,(h i).2.1,(h i).2.2⟩,
      fun h i=>⟨⟨(h i).1,(h i).2.1⟩,⟨(h i).2.2.1,(h i).2.2.2⟩⟩⟩
  intro p hp σ
  let A:=histCohomologicalAction 2 σ
  have hEq: F (histSignedMomentum σ p)*A p=A p*F p:=by
    ext i j
    let f:=fun q=>(F (histSignedMomentum σ q)*A q) i j
    let g:=fun q=>(A q*F q) i j
    have hf:AnalyticOnNhd ℂ f (actualHistoryOpenRectBox432 a b w):=by
      intro q hq
      have hq':=actualOldNativeSignedMomentumBox432 σ w q (hBox.symm ▸ hq)
      have hh:AnalyticAt ℂ (fun q=>F (histSignedMomentum σ q)) q:=
        (hA _ hq').comp (f:=histSignedMomentum σ) (g:=F) (actualOldNativeSignedMomentumAnalytic432 σ q)
      exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualHistoryMatrixMulAnalyticAt432 _ _ q hh (actualOldNativeCohomologicalActionAnalytic432 2 σ q))) i)) j
    have hg:AnalyticOnNhd ℂ g (actualHistoryOpenRectBox432 a b w):=by
      intro q hq
      exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualHistoryMatrixMulAnalyticAt432 _ _ q (actualOldNativeCohomologicalActionAnalytic432 2 σ q)
          (hA q (hBox.symm ▸ hq)))) i)) j
    have hR:∀q∈actualHistoryOpenRectBox432 a b w,(∀i,(q i).im=0)→f q=g q:=
      fun q hq hRe=>congrArg (fun M=>M i j) (hReal q (hBox.symm ▸ hq) hRe σ)
    exact actualHistoryFourAxisBoxIdentity432 f g a b w hab hw hf hg hR (hBox ▸ hp)
  have hAinv:(A p)⁻¹*A p=1:=by
    rw [actualHistCohomologicalInverse432]
    exact actualHistCohomologicalSharpMul432 2 σ p
  change (A p)⁻¹*F (histSignedMomentum σ p)*A p=F p
  rw [Matrix.mul_assoc,hEq,←Matrix.mul_assoc,hAinv,Matrix.one_mul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarSignedComplexBox432
