import ActualHardTwoDiagonalHistorySymbol432
import Mathlib.Algebra.Ring.GeomSum

/-! Literal cumulative gauge history algebra behind original
(8.9),(8.13). Actual integer line chain, full alias covariance
away from poles, and regular H seam expression. The principal
split need not be periodic; never assert it globally. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistLineQChain432 (L:ℕ)(hL:0<L)(p:HistMomentum)(i:Fin 4):
    histQ (histScale L p) i*histLine L (histScale L p) i=histQ p i:=by
  let q:=Complex.exp (Complex.I*(histScale L p i))
  have hline:histLine L (histScale L p) i=∑j:Fin L,q^j.val:=by
    unfold histLine
    apply Finset.sum_congr rfl
    intro j _
    dsimp [q]
    rw [←Complex.exp_nat_mul]
    congr 1
    ring
  have hpow:q^L=Complex.exp (Complex.I*p i):=by
    dsimp [q]
    rw [←Complex.exp_nat_mul]
    congr 1
    have h:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
    simp [histScale]
    field_simp [h] <;> ring
  rw [hline]
  change (q-1)*(∑j:Fin L,q^j.val)=_
  rw [mul_comm,Fin.sum_univ_eq_sum_range,geom_sum_mul,hpow] <;> rfl

theorem actualHistLineNegativeScale432 (L:ℕ)(p:HistMomentum):
    histScale L (-p)= -(histScale L p):=by
  funext i
  simp [histScale, neg_div]

/-- The actual physical pole split identity before seam. This is
the exact original (8.13) denominator algebra, no evaluation of
division by zero as harmonic value. -/
theorem actualRegularHscalarFromPole432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:S.s p≠0)(hb:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0)
    (hchain:(∑i:Fin 4,histQ p i*histQstar p i/S.a p i)=
      S.s p/(S.b p*S.b (-p))):
    actualRegularHscalar S p=
      (∑i:Fin 4,histQ p i*histQstar p i/S.Ghat p i)/S.s p:=by
  have hslot (i:Fin 4):
      histQ p i*histQstar p i/S.Ghat p i=
      histQ p i*histQstar p i/S.a p i-
        S.s p*(histQ p i*histQstar p i*S.rem p i/(S.a p i*S.Ghat p i)):=by
    field_simp [ha i,hG i] <;> simp [ActualDiagonalPoleSplit.Ghat] <;> ring
  unfold actualRegularHscalar
  simp_rw [hslot,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [hchain]
  field_simp [hs,hb] <;> ring

def actualHistoryMerRho432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):ℂ:=
  ∑i:Fin 4,histQ p i*histQstar p i/S.Gmer p i

theorem actualRegularHSeamDenominator432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:S.s p≠0)(hb:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0)
    (hchain:(∑i:Fin 4,histQ p i*histQstar p i/S.a p i)=
      S.s p/(S.b p*S.b (-p))) (i j:Fin 4):
    S.Ghat p i*S.Ghat p j*actualRegularHscalar S p=
      S.Gmer p i*S.Gmer p j*actualHistoryMerRho432 S p:=by
  rw [actualRegularHscalarFromPole432 S p hs hb ha hG hchain]
  unfold actualHistoryMerRho432 ActualDiagonalPoleSplit.Gmer
  have hslot (k:Fin 4):
    histQ p k*histQstar p k/(S.Ghat p k/S.s p)=
      S.s p*(histQ p k*histQstar p k/S.Ghat p k):=by
    field_simp [hs,hG k] <;> ring
  simp_rw [hslot,←Finset.mul_sum]
  field_simp [hs] <;> ring

/-- Full actual regular meromorphic covariance recursion on its
true nonzero pole domain. The principal l term and actual noise
are retained once; useful for periodic alias seams. -/
theorem actualOrdinaryPoleStepFullCovariance432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hs:S.s (histScale step.L p)≠0):
    (actualOrdinaryPoleStep S step).Gmer p i=
      (∑l:HistAlias step.L,
        let k:=histAliasMomentum step.L p l
        histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i)/
        (step.L:ℂ)^4+(step.κ:ℂ)⁻¹:=by
  classical
  let l0:=histPrincipalAlias step.L step.hL
  let f:=fun l:HistAlias step.L=>
    let k:=histAliasMomentum step.L p l
    histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hsum:(∑l:HistAlias step.L,f l)=∑l∈Finset.univ.erase l0,f l+f l0:=by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ l0)).symm
  change (actualOrdinaryPoleStep S step).Gmer p i=(∑l,f l)/(step.L:ℂ)^4+_
  rw [hsum]
  have hpf:histAliasMomentum step.L p l0=histScale step.L p:=
    histAliasPrincipalMomentum step.L step.hL p
  unfold ActualDiagonalPoleSplit.Gmer ActualDiagonalPoleSplit.Ghat actualOrdinaryPoleStep
  simp only [f,hpf]
  dsimp [l0]
  simp only [ActualDiagonalPoleSplit.Gmer, ActualDiagonalPoleSplit.Ghat]
  field_simp [hL,hs] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistLineQChain432
#print axioms Step17Source.Occupied.HardTwo.actualRegularHSeamDenominator432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryPoleStepFullCovariance432
