import ActualOrdinaryA0MeromorphicStationaryRows432

/-! Literal actual regular-A0 stationary rows, after exact
meromorphic rebind on the admitted puncture. The source hK/hA
are the immediately preceding exact six-face/pole-removal results,
not independent arbitrary numerical tensors. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualRegularA0PhysicalStationaryRows432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hs:S.s (histScale step.L p)≠0)(hκ:step.κ≠0)
    (hGfine:∀l:HistAlias step.L,∀i,S.Gmer (histAliasMomentum step.L p l) i≠0)
    (hGout:∀i,(actualOrdinaryPoleStep S step).Gmer p i≠0)
    (hrfine:∀l:HistAlias step.L,actualHistoryMerRho432 S (histAliasMomentum step.L p l)≠0)
    (hrout:actualHistoryMerRho432 (actualOrdinaryPoleStep S step) p≠0)
    (hD:actualA0MerWeightDen432 S step p≠0)
    (hA:∀l:HistAlias step.L,actualRegularA0Alias S step p l=actualA0MerSplit432 S step p l)
    (hK:∀l:HistAlias step.L,actualHistCurvatureK432 S (histAliasMomentum step.L p l)=
      actualHistRankOneK432 S (histAliasMomentum step.L p l))
    (hKo:actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p=
      actualHistRankOneK432 (actualOrdinaryPoleStep S step) p):
    let O:=actualOrdinaryPoleStep S step
    (∀l:HistAlias step.L,∀i j:Fin 4,
      let k:=histAliasMomentum step.L p l
      (step.L:ℂ)^4*(∑r:Fin 4,actualHistCurvatureK432 S k i r*
        actualRegularA0Alias S step p l r j)=
      histFilterStar step.L step.J k i*actualHistCurvatureK432 O p i j) ∧
    (∀i j:Fin 4,
      (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
        actualRegularA0Alias S step p l i j)=
      (if i=j then 1 else 0)-(step.κ:ℂ)⁻¹*actualHistCurvatureK432 O p i j) ∧
    (∀j:Fin 4,(∑i:Fin 4,histQstar p i*
      actualHistCurvatureK432 O p i j)=0):=by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro l i j
    simp_rw [hA l,hK l,hKo]
    exact actualA0FineStationary432 S step p l (hGfine l) (hrfine l) hrout i j
  · intro i j
    simp_rw [hA,hKo]
    exact actualA0CoarseStationary432 S step p hs hGout hD i j
  · intro j
    rw [hKo]
    exact actualHistQstarRankOneK432 (actualOrdinaryPoleStep S step) p hrout j

/-- Exact safe punctured pole data already supplied by the actual
regular-H/principal-chain construction, with no free matrix. -/
structure ActualA0PoleSafe432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):Prop where
  hs:S.s p≠0
  hb:S.b p*S.b (-p)≠0
  ha:∀i,S.a p i≠0
  hg:∀i,S.Ghat p i≠0
  hh:actualRegularHscalar S p≠0
  hc:(∑i:Fin 4,histQ p i*histQstar p i/S.a p i)=S.s p/(S.b p*S.b (-p))

theorem actualA0PoleSafeRho432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (h:ActualA0PoleSafe432 S p):actualHistoryMerRho432 S p≠0:=by
  rw [actualA0MerRhoEq432 S p h.hs h.hb h.ha h.hg h.hc]
  exact mul_ne_zero (pow_ne_zero 2 h.hs) h.hh

/-- All literal component identities now discharged from the actual
safe pole and one-step denominator data, not a supplied A0/K. -/
theorem actualA0PhysicalStationaryFromPole432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hκ:step.κ≠0)
    (hFine:∀l:HistAlias step.L,ActualA0PoleSafe432 S (histAliasMomentum step.L p l))
    (hOut:ActualA0PoleSafe432 (actualOrdinaryPoleStep S step) p)
    (hb:histLocalBoxPower step (histScale step.L p)≠0)
    (hv:histVregular S step p≠0):
    let O:=actualOrdinaryPoleStep S step
    (∀l:HistAlias step.L,∀i j:Fin 4,
      let k:=histAliasMomentum step.L p l
      (step.L:ℂ)^4*(∑r:Fin 4,actualHistCurvatureK432 S k i r*
        actualRegularA0Alias S step p l r j)=
      histFilterStar step.L step.J k i*actualHistCurvatureK432 O p i j) ∧
    (∀i j:Fin 4,
      (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
        actualRegularA0Alias S step p l i j)=
      (if i=j then 1 else 0)-(step.κ:ℂ)⁻¹*actualHistCurvatureK432 O p i j) ∧
    (∀j:Fin 4,(∑i:Fin 4,histQstar p i*
      actualHistCurvatureK432 O p i j)=0):=by
  let O:=actualOrdinaryPoleStep S step
  have hp:=hFine (histPrincipalAlias step.L step.hL)
  rw [histAliasPrincipalMomentum] at hp
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hD:actualA0MerWeightDen432 S step p≠0:=by
    rw [actualA0MerWeightDenEq432 S step p hp.hs]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hL) hv) hOut.hs
  have hA (l:HistAlias step.L):
      actualRegularA0Alias S step p l=actualA0MerSplit432 S step p l:=by
    rw [actualA0RegularMeromorphic432 S step p l hp.hs hκ hb hv hOut.hg]
    symm
    exact actualA0MerSplitExpanded432 S step p l hp.hs hOut.hg hOut.hh
      (actualA0LambdaCoarse432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc)
      (actualA0MerRhoEq432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc)
  apply actualRegularA0PhysicalStationaryRows432 S step p hp.hs hκ
    (fun l i=>div_ne_zero ((hFine l).hg i) (hFine l).hs)
    (fun i=>div_ne_zero (hOut.hg i) hOut.hs)
    (fun l=>actualA0PoleSafeRho432 S _ (hFine l))
    (actualA0PoleSafeRho432 O p hOut) hD hA
  · intro l
    exact actualHistCurvatureKRankOne432 S _ (hFine l).hs (hFine l).hb
      (hFine l).ha (hFine l).hg (actualA0PoleSafeRho432 S _ (hFine l)) (hFine l).hc
  · exact actualHistCurvatureKRankOne432 O p hOut.hs hOut.hb hOut.ha hOut.hg
      (actualA0PoleSafeRho432 O p hOut) hOut.hc

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRegularA0PhysicalStationaryRows432
#print axioms Step17Source.Occupied.HardTwo.actualA0PhysicalStationaryFromPole432
