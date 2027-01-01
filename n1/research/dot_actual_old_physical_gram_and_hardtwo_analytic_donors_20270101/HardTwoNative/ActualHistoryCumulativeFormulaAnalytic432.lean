import ActualHistoryUniformPoleAnalytic432
import ActualHistoryLocalBoxIdentity432
import ActualHistoryRealPrincipalFactors432

/-! Analytic continuation of the literal cumulative regular
remainder formula on the one actual numerical physical box,
not a pointwise continuation only at harmonic real p. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators

theorem actualHistScaleUpAnalyticAt432 (L:ℕ)(p:HistMomentum):
    AnalyticAt ℂ (actualHistScaleUp432 L) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  exact analyticAt_const.mul (actualHistCoordAnalyticAt432 i p)

theorem actualHistCumulativeBoxAnalyticAt432 (steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum):AnalyticAt ℂ (actualHistCumulative432 steps).box p:=by
  induction steps using List.reverseRecOn with
  | nil=>exact analyticAt_const
  | append_singleton ss s ih=>
    rw [actualHistCumulativeAppendLast432]
    exact ih.mul (((actualHistBoxAnalyticAt432 s.L _).comp
      (actualHistScaleUpAnalyticAt432 (actualHistCumulative432 ss).width p)).pow s.J)

theorem actualHistFilterCumulativeAnalyticAt432 (C:ActualHistCumulative432)
    (hC:∀p,AnalyticAt ℂ C.box p)(p:HistMomentum)(i:Fin 4):
    AnalyticAt ℂ (fun q=>actualHistCumulativeFilter432 C q i) p:=
  (hC p).mul (actualHistLineAnalyticAt432 C.width i p)

theorem actualHistCumulativePullAnalyticAt432 (C:ActualHistCumulative432)
    (hC:∀p,AnalyticAt ℂ C.box p)(G:HistMomentum→Fin 4→ℂ)
    (p:HistMomentum)(i:Fin 4)
    (hG:∀l:HistAlias C.width,AnalyticAt ℂ (fun q=>G q i) (histAliasMomentum C.width p l)):
    AnalyticAt ℂ (fun q=>actualHistCumulativePull432 C G q i) p:=by
  unfold actualHistCumulativePull432
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro l _
  let k:=histAliasMomentum C.width p l
  have hk:=actualHistAliasAnalyticAt432 C.width l p
  have hneg:AnalyticAt ℂ (fun q:HistMomentum=>-histAliasMomentum C.width q l) p := hk.neg
  exact (((actualHistFilterCumulativeAnalyticAt432 C hC k i).comp hk).mul
    ((actualHistFilterCumulativeAnalyticAt432 C hC (-k) i).comp (f:=fun q:HistMomentum=>-histAliasMomentum C.width q l) hneg)).mul (AnalyticAt.comp (g:=fun q:HistMomentum=>G q i) (f:=fun q:HistMomentum=>histAliasMomentum C.width q l) (hG l) hk)

theorem actualHistCumulativeNonprincipalAnalyticAt432 (C:ActualHistCumulative432)
    (hCp:0<C.width)(hC:∀p,AnalyticAt ℂ C.box p)(G:HistMomentum→Fin 4→ℂ)
    (p:HistMomentum)(i:Fin 4)
    (hG:∀l∈Finset.univ.erase (histPrincipalAlias C.width hCp),
      AnalyticAt ℂ (fun q=>G q i) (histAliasMomentum C.width p l)):
    AnalyticAt ℂ (fun q=>actualHistCumulativeNonprincipalPull432 C hCp G q i) p:=by
  unfold actualHistCumulativeNonprincipalPull432
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro l hl
  let k:=histAliasMomentum C.width p l
  have hk:=actualHistAliasAnalyticAt432 C.width l p
  have hneg:AnalyticAt ℂ (fun q:HistMomentum=>-histAliasMomentum C.width q l) p := hk.neg
  exact (((actualHistFilterCumulativeAnalyticAt432 C hC k i).comp hk).mul
    ((actualHistFilterCumulativeAnalyticAt432 C hC (-k) i).comp (f:=fun q:HistMomentum=>-histAliasMomentum C.width q l) hneg)).mul (AnalyticAt.comp (g:=fun q:HistMomentum=>G q i) (f:=fun q:HistMomentum=>histAliasMomentum C.width q l) (hG l hl) hk)

theorem actualHistNoiseValueAnalyticAt432 (ns:List ActualHistNoiseEndpoint432)
    (hN:∀n∈ns,∀p,AnalyticAt ℂ n.1.box p)(p:HistMomentum)(i:Fin 4):
    AnalyticAt ℂ (fun q=>actualHistNoiseValue432 ns q i) p:=by
  induction ns with
  | nil=>exact analyticAt_const
  | cons n ns ih=>
    change AnalyticAt ℂ (fun q=>actualHistCumulativePull432 n.1
      (fun _ _=>(n.2:ℂ)⁻¹) q i+actualHistNoiseValue432 ns q i) p
    exact (actualHistCumulativePullAnalyticAt432 n.1 (hN n (by simp)) _ p i
      (fun _=>analyticAt_const)).add (ih (fun m hm=>hN m (by simp [hm])))

def actualHistCumulativeRemainderValue432 (steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4):ℂ:=
  let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
  let hC:0<C.base.width:=by
    rw [actualDiagonalHistoryCovStateBase432]
    exact (actualDiagonalHistoryCumulativePrincipal432 steps).pos
  actualHistCumulativeNonprincipalPull432 C.base hC actualHardTwoPoleSplit.Gmer p i+
    actualHistCumulativePrincipalRemainder432 C.base p i+
    actualHistNoiseValue432 C.noise p i

theorem actualHistCumulativeRemainderValueAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(i:Fin 4):
    AnalyticAt ℂ (fun q=>actualHistCumulativeRemainderValue432 steps q i) p:=by
  let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
  have hBase:C.base=actualHistCumulative432 steps:=actualDiagonalHistoryCovStateBase432 steps
  have hPos:0<C.base.width:=hBase.symm ▸ (actualDiagonalHistoryCumulativePrincipal432 steps).pos
  have hOdd:C.base.width%2=1:=hBase.symm ▸ actualHistCumulativeWidthOdd432 steps hL
  have hBox:∀q,AnalyticAt ℂ C.base.box q:=by rw [hBase]; exact actualHistCumulativeBoxAnalyticAt432 steps
  have hNoise:∀n∈C.noise,∀q,AnalyticAt ℂ n.1.box q:=by
    intro n hn q
    obtain ⟨pre,s,tail,he,rfl⟩:=actualHistNoiseSuffixWitness432 steps n hn
    exact actualHistCumulativeBoxAnalyticAt432 tail q
  have hNon:∀l∈Finset.univ.erase (histPrincipalAlias C.base.width hPos),
      AnalyticAt ℂ (fun q=>actualHardTwoPoleSplit.Gmer q i) (histAliasMomentum C.base.width p l):=by
    intro l hl
    have hK:=actualHistAliasNumericalCube432 C.base.width hOdd p hp l
    have hD:=actualHistHardNonprincipalDenominator432 C.base.width hOdd p l
      (Finset.mem_erase.mp hl).1 (actualHistoryNumericalCubeWide432 p hp) (fun j=>(hp j).2)
    have hDpos:0<‖actualHardTwoPoleSplit.s (histAliasMomentum C.base.width p l)‖:=
      (show 0<(1+actualHistAliasSquare432 C.base.width l)/(72*(C.base.width:ℝ)^2) by
        have hD0:0≤actualHistAliasSquare432 C.base.width l:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
        positivity).trans_le hD
    exact actualHistoryGmerAnalyticAt432 actualHardTwoPoleSplit _
      (actualDiagonalHistoryUniformPoleAnalytic432 [] (by simp) _ hK) (norm_pos_iff.mp hDpos) i
  have hK:=actualHistScaleNumericalCube432 C.base.width hOdd p hp
  have hHard:ActualHistoryPoleAnalyticAt432 actualHardTwoPoleSplit (histScale C.base.width p):=
    actualDiagonalHistoryUniformPoleAnalytic432 [] (by simp) _ hK
  change AnalyticAt ℂ (fun q=>actualHistCumulativeNonprincipalPull432 C.base hPos
    actualHardTwoPoleSplit.Gmer q i+actualHistCumulativePrincipalRemainder432 C.base q i+
    actualHistNoiseValue432 C.noise q i) p
  apply AnalyticAt.add
  · apply AnalyticAt.add
    · exact actualHistCumulativeNonprincipalAnalyticAt432 C.base hPos hBox _ p i hNon
    · unfold actualHistCumulativePrincipalRemainder432
      have hk:=actualHistScaleAnalyticAt432 C.base.width p
      exact ((((actualHistFilterCumulativeAnalyticAt432 C.base hBox _ i).comp hk).mul
        ((actualHistFilterCumulativeAnalyticAt432 C.base hBox _ i).comp hk.neg)).mul
        ((hHard.rem i).comp hk )).div_const
  · exact actualHistNoiseValueAnalyticAt432 C.noise hNoise p i

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCumulativeRemainderValueAnalyticAt432
