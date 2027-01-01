import ActualHistoryRankOneGaugeRows432
import ActualHistoryCenteredAliasGeometry432
import ActualRegularHistoryPrincipalChain432

/-! Exact literal meromorphic A0 rank-one split, actual alias
chain in both analytic signs. No new momentum replacement. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualA0AliasChain432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (l:HistAlias L)(i:Fin 4):
    histQ (histAliasMomentum L p l) i*histLine L (histAliasMomentum L p l) i=
      histQ p i:=by
  let off:=actualHistAliasOffset432 L l
  have hk:histAliasMomentum L p l=histScale L (actualHistoryMomentumTranslate432 p off):=by
    funext j
    simp [histAliasMomentum,histScale,actualHistoryMomentumTranslate432,off,
      actualHistAliasOffset432,Int.cast_sub]
    have hc : (((L-1)/2:ℕ):ℂ) = (((((L-1:ℕ):ℤ)/2):ℤ):ℂ) := by
      simpa only [Int.cast_natCast, Nat.cast_ofNat] using congrArg (fun n : ℤ => (n : ℂ)) (Int.natCast_div (L-1) 2)
    rw [hc]
  rw [hk,actualHistLineQChain432 L hL,actualHistQPeriod432]

theorem actualA0AliasStarChain432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (l:HistAlias L)(i:Fin 4):
    histQstar (histAliasMomentum L p l) i*histLine L (-(histAliasMomentum L p l)) i=
      histQstar p i:=by
  let off:=actualHistAliasOffset432 L l
  have hk:-(histAliasMomentum L p l)=histScale L (actualHistoryMomentumTranslate432 (-p) (-off)):=by
    funext j
    simp [histAliasMomentum,histScale,actualHistoryMomentumTranslate432,off,
      actualHistAliasOffset432,Int.cast_sub]
    have hc : (((L-1)/2:ℕ):ℂ) = (((((L-1:ℕ):ℤ)/2):ℤ):ℂ) := by
      simpa only [Int.cast_natCast, Nat.cast_ofNat] using congrArg (fun n : ℤ => (n : ℂ)) (Int.natCast_div (L-1) 2)
    rw [hc] <;> ring
  unfold histQstar
  rw [hk,actualHistLineQChain432 L hL,actualHistQPeriod432]

def actualA0MerLambda432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)(j:Fin 4):ℂ:=
  histQstar p j/(S.Gmer p j*actualHistoryMerRho432 S p)

def actualA0MerSplit432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix (Fin 4) (Fin 4) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  fun i j=>
    S.Gmer k i*histFilterStar step.L step.J k i/(step.L:ℂ)^4*
      actualHistRankOneK432 O p i j+
    histQ k i*actualA0MerWeight432 S step p l*actualA0MerLambda432 O p j

theorem actualA0MerRhoEq432 (O:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:O.s p≠0)(hb:O.b p*O.b (-p)≠0)
    (ha:∀i,O.a p i≠0)(hG:∀i,O.Ghat p i≠0)
    (hc:(∑i:Fin 4,histQ p i*histQstar p i/O.a p i)=O.s p/(O.b p*O.b (-p))):
    actualHistoryMerRho432 O p=O.s p^2*actualRegularHscalar O p:=by
  rw [actualRegularHscalarFromPole432 O p hs hb ha hG hc]
  unfold actualHistoryMerRho432 ActualDiagonalPoleSplit.Gmer
  have hslot (k:Fin 4):histQ p k*histQstar p k/(O.Ghat p k/O.s p)=
    O.s p*(histQ p k*histQstar p k/O.Ghat p k):=by
    field_simp [hs,hG k] <;> ring
  simp_rw [hslot,←Finset.mul_sum]
  field_simp [hs] <;> ring

/-- The actual divided meromorphic scalar at the coarse momentum;
one power s' remains, exactly as in (8.18). -/
theorem actualA0LambdaCoarse432 (O:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:O.s p≠0)(hb:O.b p*O.b (-p)≠0)
    (ha:∀i,O.a p i≠0)(hG:∀i,O.Ghat p i≠0)
    (hc:(∑i:Fin 4,histQ p i*histQstar p i/O.a p i)=O.s p/(O.b p*O.b (-p)))
    (j:Fin 4):
    actualA0MerLambda432 O p j=histQstar p j/
      (O.s p*O.Ghat p j*actualRegularHscalar O p):=by
  have hR:=actualA0MerRhoEq432 O p hs hb ha hG hc
  rw [actualA0MerLambda432,hR,ActualDiagonalPoleSplit.Gmer]
  congr 1
  field_simp [hs] <;> ring

theorem actualA0MerSplitExpanded432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hs:S.s (histScale step.L p)≠0)
    (hG:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hH:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hLambda:∀j,actualA0MerLambda432 (actualOrdinaryPoleStep S step) p j=
      histQstar p j/((actualOrdinaryPoleStep S step).s p*
       (actualOrdinaryPoleStep S step).Ghat p j*
       actualRegularHscalar (actualOrdinaryPoleStep S step) p))
    (hR:actualHistoryMerRho432 (actualOrdinaryPoleStep S step) p=
      (actualOrdinaryPoleStep S step).s p^2*
      actualRegularHscalar (actualOrdinaryPoleStep S step) p):
    actualA0MerSplit432 S step p l=actualA0MerExpanded432 S step p l:=by
  classical
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hO:(actualOrdinaryPoleStep S step).s p≠0:=mul_ne_zero (pow_ne_zero _ hL) hs
  ext i j
  unfold actualA0MerSplit432 actualA0MerExpanded432 actualHistRankOneK432 actualA0MerCl432
  simp only [hLambda,hR,show ∀i,(actualOrdinaryPoleStep S step).Gmer p i=
    (actualOrdinaryPoleStep S step).Ghat p i/(actualOrdinaryPoleStep S step).s p from fun _=>rfl]
  rw [show histFilterStar step.L step.J (histAliasMomentum step.L p l) i=
    histLocalBoxPower step (-(histAliasMomentum step.L p l))*
    histLine step.L (-(histAliasMomentum step.L p l)) i from rfl]
  rw [←actualA0AliasChain432 step.L step.hL p l i]
  by_cases hij:i=j
  · subst j
    simp only [if_true]
    field_simp [hL,hO,hG i,hH] <;> ring
  · simp only [hij,if_false]
    field_simp [hL,hO,hG i,hG j,hH] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0MerSplitExpanded432
