import ActualHistoryCumulativeDigitFilter432

/-! Exact cumulative principal coefficients of the actual
recursive pole split, preserving the special hard2 base.
Chronological append has no principal pole division. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

structure ActualHistCumulative432 where
  width:ℕ
  box:HistMomentum→ℂ

def actualHistEmptyCumulative432:ActualHistCumulative432:=⟨1,fun _=>1⟩

def actualHistAppendCumulative432 (C:ActualHistCumulative432)(s:ActualOrdinaryHistoryStep):
    ActualHistCumulative432:=
  ⟨s.L*C.width,fun k=>C.box k*histBox s.L (actualHistScaleUp432 C.width k)^s.J⟩

def actualHistCumulative432 (steps:List ActualOrdinaryHistoryStep):ActualHistCumulative432:=
  steps.foldl actualHistAppendCumulative432 actualHistEmptyCumulative432

theorem actualHistScaleCompound432 (A B:ℕ)(hA:0<A)(hB:0<B)(p:HistMomentum):
    histScale A (histScale B p)=histScale (B*A) p:=by
  have hAc:(A:ℂ)≠0:=by exact_mod_cast hA.ne'
  have hBc:(B:ℂ)≠0:=by exact_mod_cast hB.ne'
  funext i
  simp [histScale,Nat.cast_mul]
  field_simp [hAc,hBc]

theorem actualHistScaleUpCancel432 (A B:ℕ)(hA:0<A)(hB:0<B)(p:HistMomentum):
    actualHistScaleUp432 A (histScale (B*A) p)=histScale B p:=by
  have hAc:(A:ℂ)≠0:=by exact_mod_cast hA.ne'
  have hBc:(B:ℂ)≠0:=by exact_mod_cast hB.ne'
  funext i
  simp [actualHistScaleUp432,histScale,Nat.cast_mul]
  field_simp [hAc,hBc]

structure ActualHistCumulativePrincipal432
    (base S:ActualDiagonalPoleSplit)(C:ActualHistCumulative432):Prop where
  pos:0<C.width
  s:∀p,S.s p=(C.width:ℂ)^2*base.s (histScale C.width p)
  b:∀p,S.b p=C.box (histScale C.width p)*base.b (histScale C.width p)
  a:∀p i,S.a p i=
    C.box (histScale C.width p)*C.box (histScale C.width (-p))*
      histLine C.width (histScale C.width p) i*histLine C.width (histScale C.width (-p)) i*
      base.a (histScale C.width p) i/(C.width:ℂ)^2

theorem actualHistCumulativePrincipalEmpty432 (base:ActualDiagonalPoleSplit):
    ActualHistCumulativePrincipal432 base base actualHistEmptyCumulative432:=by
  have hscale:∀p:HistMomentum,histScale 1 p=p:=by intro p; funext i; simp [histScale, neg_div]
  constructor
  · decide
  · intro p; simp [actualHistEmptyCumulative432,hscale]
  · intro p; simp [actualHistEmptyCumulative432,hscale]
  · intro p i; simp [actualHistEmptyCumulative432,hscale,histLine]

theorem actualHistCumulativePrincipalAppend432
    (base S:ActualDiagonalPoleSplit)(C:ActualHistCumulative432)(s:ActualOrdinaryHistoryStep)
    (h:ActualHistCumulativePrincipal432 base S C):
    ActualHistCumulativePrincipal432 base (actualOrdinaryPoleStep S s)
      (actualHistAppendCumulative432 C s):=by
  have hC:(C.width:ℂ)≠0:=by exact_mod_cast h.pos.ne'
  have hL:(s.L:ℂ)≠0:=by exact_mod_cast s.hL.ne'
  have hneg:∀p:HistMomentum,-histScale s.L p=histScale s.L (-p):=by
    intro p; funext i; simp [histScale, neg_div]
  constructor
  · exact Nat.mul_pos s.hL h.pos
  · intro p
    simp only [actualOrdinaryPoleStep,actualHistAppendCumulative432,h.s,
      actualHistScaleCompound432 C.width s.L h.pos s.hL,Nat.cast_mul]
    ring
  · intro p
    simp only [actualOrdinaryPoleStep,actualHistAppendCumulative432,h.b,
      actualHistScaleCompound432 C.width s.L h.pos s.hL,
      actualHistScaleUpCancel432 C.width s.L h.pos s.hL]
    ring
  · intro p i
    simp only [actualOrdinaryPoleStep,h.a,histFilter,histFilterStar,hneg,
      actualHistAppendCumulative432,
      actualHistScaleCompound432 C.width s.L h.pos s.hL,
      actualHistLineMul432 C.width s.L,
      actualHistScaleUpCancel432 C.width s.L h.pos s.hL,Nat.cast_mul]
    field_simp [hC,hL] <;> ring

theorem actualHistCumulativePrincipalFold432
    (steps:List ActualOrdinaryHistoryStep)(base S:ActualDiagonalPoleSplit)(C:ActualHistCumulative432)
    (h:ActualHistCumulativePrincipal432 base S C):
    ActualHistCumulativePrincipal432 base (steps.foldl actualOrdinaryPoleStep S)
      (steps.foldl actualHistAppendCumulative432 C):=by
  induction steps generalizing S C with
  | nil=>exact h
  | cons s steps ih=>
    exact ih _ _ (actualHistCumulativePrincipalAppend432 base S C s h)

/-- Literal principal coefficients of the actual hard2 + ordinary history,
not an independently introduced meromorphic covariance. -/
theorem actualDiagonalHistoryCumulativePrincipal432 (steps:List ActualOrdinaryHistoryStep):
    ActualHistCumulativePrincipal432 actualHardTwoPoleSplit (actualDiagonalHistory steps)
      (actualHistCumulative432 steps):=
  actualHistCumulativePrincipalFold432 steps actualHardTwoPoleSplit actualHardTwoPoleSplit
    actualHistEmptyCumulative432 (actualHistCumulativePrincipalEmpty432 _)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryCumulativePrincipal432
