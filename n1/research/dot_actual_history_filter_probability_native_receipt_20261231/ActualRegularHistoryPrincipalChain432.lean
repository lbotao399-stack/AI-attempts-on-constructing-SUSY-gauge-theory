import ActualRegularHistoryPoleSeamAlgebra432

/-! Exact actual principal line/filter algebra propagated from
hard-two special prefix through variable ordinary soft history.
Nonzero premises are literal actual principal line/box/metric
factors (proved on smaller admitted complex cube), not generic
Ward/positivity substitution. No division by the principal s. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def ActualRegularHistoryPrincipalChainAt432
    (S:ActualDiagonalPoleSplit)(p:HistMomentum):Prop:=
  (∑i:Fin 4,histQ p i*histQstar p i/S.a p i)=
    S.s p/(S.b p*S.b (-p))

theorem actualHistLineQStarChain432 (L:ℕ)(hL:0<L)(p:HistMomentum)(i:Fin 4):
    histQstar (histScale L p) i*histLine L (-(histScale L p)) i=histQstar p i:=by
  have h:=actualHistLineQChain432 L hL (-p) i
  simpa [histQstar,actualHistLineNegativeScale432] using h

theorem actualHardTwoPrincipalChain432 (p:HistMomentum)
    (hL:∀i,histLine 2 (histScale 2 p) i≠0)
    (hR:∀i,histLine 2 (-(histScale 2 p)) i≠0):
    ActualRegularHistoryPrincipalChainAt432 actualHardTwoPoleSplit p:=by
  unfold ActualRegularHistoryPrincipalChainAt432
  have hslot (i:Fin 4):
      histQ p i*histQstar p i/actualHardTwoPoleSplit.a p i=
      (4:ℂ)*(histQ (histScale 2 p) i*histQstar (histScale 2 p) i):=by
    rw [←actualHistLineQChain432 2 (by decide) p i,
      ←actualHistLineQStarChain432 2 (by decide) p i]
    change _ / (histLine 2 (histScale 2 p) i*histLine 2 (-histScale 2 p) i/4)=_
    field_simp [hL i,hR i]
  simp_rw [hslot,←Finset.mul_sum]
  simp [actualHardTwoPoleSplit,histDelta]

theorem actualOrdinaryPrincipalChainStep432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hPrev:ActualRegularHistoryPrincipalChainAt432 S (histScale step.L p))
    (hA:∀i,S.a (histScale step.L p) i≠0)
    (hB:S.b (histScale step.L p)≠0)
    (hB':S.b (-(histScale step.L p))≠0)
    (hbox:histBox step.L (histScale step.L p)≠0)
    (hbox':histBox step.L (-(histScale step.L p))≠0)
    (hL:∀i,histLine step.L (histScale step.L p) i≠0)
    (hR:∀i,histLine step.L (-(histScale step.L p)) i≠0):
    ActualRegularHistoryPrincipalChainAt432 (actualOrdinaryPoleStep S step) p:=by
  let k:=histScale step.L p
  let B:=histBox step.L k^step.J
  let B':=histBox step.L (-k)^step.J
  have hLc:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hBn:B≠0:=pow_ne_zero _ hbox
  have hBn':B'≠0:=pow_ne_zero _ hbox'
  have hslot (i:Fin 4):
      histQ p i*histQstar p i/(actualOrdinaryPoleStep S step).a p i=
      ((step.L:ℂ)^2/(B*B'))*(histQ k i*histQstar k i/S.a k i):=by
    rw [←actualHistLineQChain432 step.L step.hL p i,
      ←actualHistLineQStarChain432 step.L step.hL p i]
    change (histQ k i*histLine step.L k i)*
      (histQstar k i*histLine step.L (-k) i)/
      ((B*histLine step.L k i)*(B'*histLine step.L (-k) i)*
        S.a k i/(step.L:ℂ)^2)=_
    have hLi : histLine step.L k i ≠ 0 := hL i
    have hRi : histLine step.L (-k) i ≠ 0 := hR i
    have hAi : S.a k i ≠ 0 := hA i
    field_simp [hLc,hBn,hBn',hLi,hRi,hAi] <;> ring
  unfold ActualRegularHistoryPrincipalChainAt432 at hPrev ⊢
  simp_rw [hslot,←Finset.mul_sum]
  rw [hPrev]
  simp only [actualOrdinaryPoleStep,actualHistLineNegativeScale432]
  change ((step.L:ℂ)^2/(B*B'))*(S.s k/(S.b k*S.b (-k)))=
      (step.L:ℂ)^2*S.s k/((S.b k*B)*(S.b (-k)*B'))
  field_simp [hBn,hBn',hB,hB'] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoPrincipalChain432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryPrincipalChainStep432
