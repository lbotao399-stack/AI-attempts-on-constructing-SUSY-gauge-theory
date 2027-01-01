import ActualHistoryCumulativeDigitFilter432

/-! One exact chronological append of an admitted ordinary
filter bank. Inherited J coarse ≤ previous fine J, decrease
at most one in physical schedule. Extra product receives one
literal prefix-width box, not one factor per old depth. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

/-- Native cumulative box decomposition when a new coarser
ordinary side B is appended to actual preceding total A. -/
theorem actualHistBoxIncrement432
    (A B Jold Jnew:ℕ)(hA:A%2=1)(hB:B%2=1)(hJ:Jnew≤Jold)
    (R:ℂ)(p:HistMomentum):
    (histBox A p^Jold*R)*histBox B (actualHistScaleUp432 A p)^Jnew=
      histBox (B*A) p^Jnew*
      (R*histBox A p^(Jold-Jnew)):=by
  rw [actualHistBoxMul432 A B hA hB,mul_pow]
  have h:Jold=Jnew+(Jold-Jnew):=by omega
  conv_lhs => rw [h,pow_add]
  ring

structure ActualHistCumulativeBoxState432 where
  width:ℕ
  J:ℕ
  extra:HistMomentum→ℂ

def ActualHistCumulativeBoxState432.value
    (S:ActualHistCumulativeBoxState432)(p:HistMomentum):ℂ:=
  histBox S.width p^S.J*S.extra p

def actualHistInitialBoxState432 (s:ActualOrdinaryHistoryStep):
    ActualHistCumulativeBoxState432:=
  ⟨s.L,s.J,fun _=>1⟩

def actualHistAppendBoxState432 (S:ActualHistCumulativeBoxState432)(s:ActualOrdinaryHistoryStep):
    ActualHistCumulativeBoxState432:=
  ⟨s.L*S.width,s.J,fun p=>S.extra p*histBox S.width p^(S.J-s.J)⟩

theorem actualHistAppendBoxStateValue432
    (S:ActualHistCumulativeBoxState432)(s:ActualOrdinaryHistoryStep)
    (hS:S.width%2=1)(hs:s.L%2=1)(hJ:s.J≤S.J)(p:HistMomentum):
    (actualHistAppendBoxState432 S s).value p=
      S.value p*histBox s.L (actualHistScaleUp432 S.width p)^s.J:=
  (actualHistBoxIncrement432 S.width s.L S.J s.J hS hs hJ (S.extra p) p).symm

/-- The original increment is either zero or exactly one. -/
theorem actualHistAppendBoxStateExtra432
    (S:ActualHistCumulativeBoxState432)(s:ActualOrdinaryHistoryStep)
    (hJ:s.J≤S.J)(hJ':S.J≤s.J+1)(p:HistMomentum):
    (actualHistAppendBoxState432 S s).extra p=
      if S.J=s.J then S.extra p else S.extra p*histBox S.width p:=by
  by_cases h:S.J=s.J
  · simp [actualHistAppendBoxState432,h]
  · have he:S.J-s.J=1:=by omega
    simp [actualHistAppendBoxState432,h,he]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAppendBoxStateValue432
#print axioms Step17Source.Occupied.HardTwo.actualHistAppendBoxStateExtra432
