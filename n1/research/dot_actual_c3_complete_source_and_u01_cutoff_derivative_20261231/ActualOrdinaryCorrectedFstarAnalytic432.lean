import ActualOrdinaryCorrectedTAliasAnalytic432
import ActualOrdinaryCorrectedComplementDeficitDecomposition432
import ActualHistoryLocalBoxIdentity432
import ActualHistoryExteriorLiftPhysicalBox432
import ActualHistoryBianchiMatrixLift432

/-! Holomorphic full literal actual Fstar. Only actual finite 
pole/metric and corrected T coefficients occur. Real closure on the
same physical box propagates by the actual four-axis rectangle
identity before the genuine double lift is applied. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
open Set

theorem actualOrdinaryFstarAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum)
    (hT:∀l,AnalyticAt ℂ (fun q=>actualRegularTAlias S step q l) p)
    (hTneg:∀l,AnalyticAt ℂ (fun q=>actualRegularTAlias S step q l) (-p))
    (hK:∀l,AnalyticAt ℂ (actualModifiedHinv S row.σfine)
      (histAliasMomentum step.L p l))
    (hKo:AnalyticAt ℂ (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout) p)
    (hHo:AnalyticAt ℂ (actualModifiedH (actualOrdinaryPoleStep S step) row.σout) p):
    AnalyticAt ℂ (actualOrdinaryFstar S step row) p:=by
  have hdual (l:HistAlias step.L):
      AnalyticAt ℂ (fun q=>actualRegularTAliasDual S step q l) p:=by
    apply analyticAt_pi_iff.mpr
    intro i
    apply analyticAt_pi_iff.mpr
    intro j
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (hTneg (actualOrdinaryNegativeAlias step l))) j)) i).comp analyticAt_id.neg
  have hGram:AnalyticAt ℂ (actualTMetricGram S step row) p:=by
    unfold actualTMetricGram
    apply actualHistMatrixSmulAnalyticAt432 _ _ p analyticAt_const
    apply analyticAt_fun_sum
    intro l _
    exact actualHistoryMatrixMulAnalyticAt432 _ _ p
      (actualHistoryMatrixMulAnalyticAt432 _ _ p (hdual l)
        ((hK l).comp (actualHistAliasAnalyticAt432 step.L l p))) (hT l)
  have hZ:AnalyticAt ℂ (actualOrdinaryZstar S step row) p:=by
    unfold actualOrdinaryZstar
    apply AnalyticAt.sub (hKo.sub hGram)
    exact actualHistMatrixSmulAnalyticAt432 _ _ p analyticAt_const
      (actualHistoryMatrixMulAnalyticAt432 _ _ p (actualHistD1AnalyticAt432 p)
        (actualHistD1starAnalyticAt432 p))
  unfold actualOrdinaryFstar
  exact actualHistoryMatrixMulAnalyticAt432 _ _ p
    (actualHistoryMatrixMulAnalyticAt432 _ _ p hHo hZ) hHo

/-- Literal Fstar Bianchi closure extends from real points to the local
box, not to an arbitrary global extension or individual pole. -/
theorem actualOrdinaryFstarComplexBianchi432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a b:Fin 4→ℝ)(w:ℝ)(hab:∀i,a i<b i)(hw:0<w)
    (hA:∀p∈actualHistoryOpenRectBox432 a b w,
      AnalyticAt ℂ (actualOrdinaryFstar S step row) p)
    (hReal:∀p∈actualHistoryOpenRectBox432 a b w,(∀i,(p i).im=0)→
      actualOrdinaryFstar S step row p*histD1 p=0 ∧
      histD1star p*actualOrdinaryFstar S step row p=0):
    ∀p∈actualHistoryOpenRectBox432 a b w,
      actualOrdinaryFstar S step row p*histD1 p=0 ∧
      histD1star p*actualOrdinaryFstar S step row p=0:=by
  let D:=actualHistoryOpenRectBox432 a b w
  let F:=actualOrdinaryFstar S step row
  have hr (I:HistFace 2)(j:Fin 4):Set.EqOn
      (fun p=>(F p*histD1 p) I j) (fun _=>0) D:=by
    apply actualHistoryFourAxisBoxIdentity432 _ _ a b w hab hw
    · intro p hp
      exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualHistoryMatrixMulAnalyticAt432 _ _ p (hA p hp) (actualHistD1AnalyticAt432 p))) I)) j
    · exact analyticOnNhd_const
    · intro p hp hRealP
      rw [(hReal p hp hRealP).1]
      rfl
  have hl (i:Fin 4)(J:HistFace 2):Set.EqOn
      (fun p=>(histD1star p*F p) i J) (fun _=>0) D:=by
    apply actualHistoryFourAxisBoxIdentity432 _ _ a b w hab hw
    · intro p hp
      exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualHistoryMatrixMulAnalyticAt432 _ _ p (actualHistD1starAnalyticAt432 p) (hA p hp))) i)) J
    · exact analyticOnNhd_const
    · intro p hp hRealP
      rw [(hReal p hp hRealP).2]
      rfl
  intro p hp
  exact ⟨Matrix.ext (fun I j=>hr I j hp),Matrix.ext (fun i J=>hl i J hp)⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryFstarComplexBianchi432
