import ActualRegularHistorySeamMetric432
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Matrix.Normed

/-! Pointwise holomorphy of the literal actual cumulative regular
metric, proved by finite alias recursion. Only true nonprincipal
poles and actual principal nonzero factors are excluded. The
principal s may vanish, including its complex zero locus; regular
H is analytic there. No assertion arbitrary row uniform stripe. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualHistoryExpAnalyticAt432 (z:ℂ):AnalyticAt ℂ Complex.exp z:=by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  exact Filter.Eventually.of_forall (fun z => Complex.differentiableAt_exp)

theorem actualHistCoordAnalyticAt432 (i:Fin 4)(p:HistMomentum):
    AnalyticAt ℂ (fun q:HistMomentum=>q i) p:=
  (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 4 => ℂ) i).analyticAt p

theorem actualHistScaleAnalyticAt432 (L:ℕ)(p:HistMomentum):
    AnalyticAt ℂ (histScale L) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (actualHistCoordAnalyticAt432 i p).div_const

theorem actualHistAliasAnalyticAt432 (L:ℕ)(l:HistAlias L)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>histAliasMomentum L q l) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  exact ((actualHistCoordAnalyticAt432 i p).add analyticAt_const).div_const

theorem actualHistQAnalyticAt432 (i:Fin 4)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>histQ q i) p:=by
  unfold histQ
  exact ((actualHistoryExpAnalyticAt432 _).comp
    (analyticAt_const.mul (actualHistCoordAnalyticAt432 i p))).sub analyticAt_const

theorem actualHistQStarAnalyticAt432 (i:Fin 4)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>histQstar q i) p:=
  (actualHistQAnalyticAt432 i (-p)).comp analyticAt_id.neg

theorem actualHistDeltaAnalyticAt432 (p:HistMomentum):
    AnalyticAt ℂ histDelta p:=by
  unfold histDelta
  refine Finset.analyticAt_fun_sum _ ?_
  intro i _
  exact (actualHistQAnalyticAt432 i p).mul (actualHistQStarAnalyticAt432 i p)

theorem actualHistLineAnalyticAt432 (L:ℕ)(i:Fin 4)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>histLine L q i) p:=by
  unfold histLine
  refine Finset.analyticAt_fun_sum _ ?_
  intro j _
  exact (actualHistoryExpAnalyticAt432 _).comp
    (analyticAt_const.mul (actualHistCoordAnalyticAt432 i p))

theorem actualHistBoxAnalyticAt432 (L:ℕ)(p:HistMomentum):
    AnalyticAt ℂ (histBox L) p:=by
  unfold histBox
  refine Finset.analyticAt_fun_prod _ ?_
  intro i _
  apply AnalyticAt.div_const
  refine Finset.analyticAt_fun_sum _ ?_
  intro j _
  exact (actualHistoryExpAnalyticAt432 _).comp
    (analyticAt_const.mul (actualHistCoordAnalyticAt432 i p))

theorem actualHistFilterAnalyticAt432 (L J:ℕ)(i:Fin 4)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>histFilter L J q i) p:=by
  unfold histFilter
  exact ((actualHistBoxAnalyticAt432 L p).pow J).mul (actualHistLineAnalyticAt432 L i p)

theorem actualHistFilterStarAnalyticAt432 (L J:ℕ)(i:Fin 4)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>histFilterStar L J q i) p:=
  (actualHistFilterAnalyticAt432 L J i (-p)).comp analyticAt_id.neg

/-- Exact pole split functions analytic at the actual point.
Neither s nonzero nor periodicity of principal parameters. -/
structure ActualHistoryPoleAnalyticAt432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):Prop where
  s:AnalyticAt ℂ S.s p
  b:AnalyticAt ℂ S.b p
  a:∀i,AnalyticAt ℂ (fun q=>S.a q i) p
  rem:∀i,AnalyticAt ℂ (fun q=>S.rem q i) p

theorem actualHistoryGhatAnalyticAt432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (h:ActualHistoryPoleAnalyticAt432 S p)(i:Fin 4):
    AnalyticAt ℂ (fun q=>S.Ghat q i) p:=
  (h.a i).add (h.s.mul (h.rem i))

theorem actualHistoryGmerAnalyticAt432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (h:ActualHistoryPoleAnalyticAt432 S p)(hs:S.s p≠0)(i:Fin 4):
    AnalyticAt ℂ (fun q=>S.Gmer q i) p:=
  (actualHistoryGhatAnalyticAt432 S p h i).div h.s hs

/-- Actual hard-two special initial split. All fifteen physical
nonprincipal denominator points are screened, the principal
quadratic pole never divided in the stored rem. -/
theorem actualHardTwoPoleAnalyticAt432 (p:HistMomentum)
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias 2 (by decide)),
      histDelta (histAliasMomentum 2 p l)≠0):
    ActualHistoryPoleAnalyticAt432 actualHardTwoPoleSplit p:=by
  constructor
  · exact analyticAt_const.mul ((actualHistDeltaAnalyticAt432 _).comp (actualHistScaleAnalyticAt432 2 p))
  · exact analyticAt_const
  · intro i
    change AnalyticAt ℂ (fun q => histLine 2 (histScale 2 q) i *
      histLine 2 (-histScale 2 q) i / 4) p
    have hs := actualHistScaleAnalyticAt432 2 p
    have hsn : AnalyticAt ℂ (fun q=> -histScale 2 q) p := hs.neg
    have h1:AnalyticAt ℂ (fun q=>histLine 2 (histScale 2 q) i) p :=
      AnalyticAt.comp (g:=fun q=>histLine 2 q i) (f:=histScale 2)
        (actualHistLineAnalyticAt432 2 i (histScale 2 p)) hs
    have h2:AnalyticAt ℂ (fun q=>histLine 2 (-histScale 2 q) i) p :=
      AnalyticAt.comp (g:=fun q=>histLine 2 q i) (f:=fun q=> -histScale 2 q)
        (actualHistLineAnalyticAt432 2 i (-histScale 2 p)) hsn
    exact (h1.mul h2).div_const
  · intro i
    change AnalyticAt ℂ (fun q=>
      (∑l∈Finset.univ.erase (histPrincipalAlias 2 (by decide)),
        histLine 2 (histAliasMomentum 2 q l) i*
        histLine 2 (-histAliasMomentum 2 q l) i/histDelta (histAliasMomentum 2 q l))/16) p
    apply AnalyticAt.div_const
    refine Finset.analyticAt_fun_sum _ ?_
    intro l hl
    let k:=histAliasMomentum 2 p l
    have hK:=actualHistAliasAnalyticAt432 2 l p
    have hn : AnalyticAt ℂ (fun q=> -histAliasMomentum 2 q l) p := hK.neg
    have hd : AnalyticAt ℂ (fun q=>histDelta (histAliasMomentum 2 q l)) p :=
      AnalyticAt.comp (g:=histDelta) (f:=fun q=>histAliasMomentum 2 q l)
        (actualHistDeltaAnalyticAt432 k) hK
    have h1:AnalyticAt ℂ (fun q=>histLine 2 (histAliasMomentum 2 q l) i) p :=
      AnalyticAt.comp (g:=fun q=>histLine 2 q i) (f:=fun q=>histAliasMomentum 2 q l)
        (actualHistLineAnalyticAt432 2 i k) hK
    have h2:AnalyticAt ℂ (fun q=>histLine 2 (-histAliasMomentum 2 q l) i) p :=
      AnalyticAt.comp (g:=fun q=>histLine 2 q i) (f:=fun q=> -histAliasMomentum 2 q l)
        (actualHistLineAnalyticAt432 2 i (-k)) hn
    exact (h1.mul h2).div hd (hD l hl)

/-- Exact variable ordinary actual pole recursion, with only
nonprincipal meromorphic denominators screened. -/
theorem actualOrdinaryPoleStepAnalyticAt432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h0:ActualHistoryPoleAnalyticAt432 S (histScale step.L p))
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0):
    ActualHistoryPoleAnalyticAt432 (actualOrdinaryPoleStep S step) p:=by
  let k:=histScale step.L p
  have hk:=actualHistScaleAnalyticAt432 step.L p
  constructor
  · exact analyticAt_const.mul (h0.s.comp hk)
  · exact (h0.b.comp hk).mul (((actualHistBoxAnalyticAt432 step.L k).comp hk).pow step.J)
  · intro i
    change AnalyticAt ℂ (fun q=>histFilter step.L step.J (histScale step.L q) i*
      histFilterStar step.L step.J (histScale step.L q) i*S.a (histScale step.L q) i/(step.L:ℂ)^2) p
    have h1:AnalyticAt ℂ (fun q=>histFilter step.L step.J (histScale step.L q) i) p :=
      AnalyticAt.comp (g:=fun q=>histFilter step.L step.J q i) (f:=histScale step.L)
        (actualHistFilterAnalyticAt432 step.L step.J i k) hk
    have h2:AnalyticAt ℂ (fun q=>histFilterStar step.L step.J (histScale step.L q) i) p :=
      AnalyticAt.comp (g:=fun q=>histFilterStar step.L step.J q i) (f:=histScale step.L)
        (actualHistFilterStarAnalyticAt432 step.L step.J i k) hk
    have h3:AnalyticAt ℂ (fun q=>S.a (histScale step.L q) i) p :=
      AnalyticAt.comp (g:=fun q=>S.a q i) (f:=histScale step.L) (h0.a i) hk
    exact ((h1.mul h2).mul h3).div_const
  · intro i
    apply AnalyticAt.add _ analyticAt_const
    apply AnalyticAt.div_const
    apply AnalyticAt.add
    · exact (((actualHistFilterAnalyticAt432 step.L step.J i k).comp hk).mul
        ((actualHistFilterStarAnalyticAt432 step.L step.J i k).comp hk)).mul
        ((h0.rem i).comp hk)
    · refine Finset.analyticAt_fun_sum _ ?_
      intro l hl
      let q:=histAliasMomentum step.L p l
      have hq:=actualHistAliasAnalyticAt432 step.L l p
      exact (((actualHistFilterAnalyticAt432 step.L step.J i q).comp hq).mul
        ((actualHistFilterStarAnalyticAt432 step.L step.J i q).comp hq)).mul
        ((actualHistoryGmerAnalyticAt432 S q (hA l hl) (hD l hl) i).comp hq)

/-- The regular scalar h is analytic without a principal s≠0. -/
theorem actualRegularHistoryHscalarAnalyticAt432
    (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hp:ActualHistoryPoleAnalyticAt432 S p)(hm:ActualHistoryPoleAnalyticAt432 S (-p))
    (hB:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0):
    AnalyticAt ℂ (actualRegularHscalar S) p:=by
  unfold actualRegularHscalar
  apply AnalyticAt.sub
  · exact analyticAt_const.div (hp.b.mul (hm.b.comp analyticAt_id.neg)) hB
  · refine Finset.analyticAt_fun_sum _ ?_
    intro i _
    exact (((actualHistQAnalyticAt432 i p).mul (actualHistQStarAnalyticAt432 i p)).mul
      (hp.rem i)).div ((hp.a i).mul (actualHistoryGhatAnalyticAt432 S p hp i))
      (mul_ne_zero (ha i) (hG i))

theorem actualRegularHistoryHsymbolAnalyticAt432
    (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hp:ActualHistoryPoleAnalyticAt432 S p)(hm:ActualHistoryPoleAnalyticAt432 S (-p))
    (hB:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0)
    (hH:actualRegularHscalar S p≠0):
    AnalyticAt ℂ (actualRegularHsymbol S) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases hij:i=j
  · subst j
    simp only [actualRegularHsymbol,Matrix.diagonal_apply_eq,actualRegularHentry]
    apply analyticAt_const.div
    · apply AnalyticAt.mul (actualRegularHistoryHscalarAnalyticAt432 S p hp hm hB ha hG)
      refine Finset.analyticAt_fun_prod _ ?_
      intro k _
      exact actualHistoryGhatAnalyticAt432 S p hp k
    · exact mul_ne_zero hH (Finset.prod_ne_zero_iff.mpr (fun k _=>hG k))
  · simpa [actualRegularHsymbol,Matrix.diagonal_apply,hij] using
      (analyticAt_const : AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoPoleAnalyticAt432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryPoleStepAnalyticAt432
#print axioms Step17Source.Occupied.HardTwo.actualRegularHistoryHsymbolAnalyticAt432
