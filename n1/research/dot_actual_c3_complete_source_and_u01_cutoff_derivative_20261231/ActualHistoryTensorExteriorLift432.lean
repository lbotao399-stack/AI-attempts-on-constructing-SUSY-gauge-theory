import ActualHistoryExteriorTopAnalyticZero432

/-! Actual target/source tensor lift clients for the literal
histDoubleBianchiLift. Both share the same physical momentum; only
contractions commute. The genuine analytic lift theorem acts on
one selected exterior index while the other index is fixed.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set

def ActualHistTensorAnalytic432 (D:Set HistMomentum)(u:HistTensorSymbol):Prop:=
  ∀I J,AnalyticOnNhd ℂ (fun p=>u p I J) D

def ActualHistTensorDegree432 (r s:ℕ)(u:HistTensorSymbol):Prop:=
  ∀p I J,I.card≠r ∨ J.card≠s → u p I J=0

theorem actualHistTensorTargetLiftAnalytic432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (u:HistTensorSymbol)(hu:ActualHistTensorAnalytic432 D u):
    ActualHistTensorAnalytic432 D (histLiftTarget ε u):=by
  intro I J
  exact actualHistoryExteriorLiftAnalytic432 ε hε D hDom 4 (fun p K=>u p K J)
    (fun K=>hu K J) I

theorem actualHistTensorSourceLiftAnalytic432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (u:HistTensorSymbol)(hu:ActualHistTensorAnalytic432 D u):
    ActualHistTensorAnalytic432 D (histLiftSource ε u):=by
  intro I J
  exact actualHistoryExteriorLiftAnalytic432 ε hε D hDom 4 (fun p K=>u p I K)
    (fun K=>hu I K) J

theorem actualHistTensorTargetContractAnalytic432 (ε:ℤ)
    (D:Set HistMomentum)(u:HistTensorSymbol)(hu:ActualHistTensorAnalytic432 D u):
    ActualHistTensorAnalytic432 D (histContractTarget ε u):=by
  intro I J
  exact actualHistoryExteriorContractAnalytic432 ε 4 D (fun p K=>u p K J) (fun K=>hu K J) I

theorem actualHistTensorSourceContractAnalytic432 (ε:ℤ)
    (D:Set HistMomentum)(u:HistTensorSymbol)(hu:ActualHistTensorAnalytic432 D u):
    ActualHistTensorAnalytic432 D (histContractSource ε u):=by
  intro I J
  exact actualHistoryExteriorContractAnalytic432 ε 4 D (fun p K=>u p I K) (fun K=>hu I K) J

/-- Actual lift degree in target argument, passive independent index
support retained (but not closure at shared p). -/
theorem actualHistTensorTargetLiftDegree432 (ε:ℤ)(r s:ℕ)(u:HistTensorSymbol)
    (hu:ActualHistTensorDegree432 r s u):ActualHistTensorDegree432 (r+1) s (histLiftTarget ε u):=by
  intro p I J h
  rcases h with hI|hJ
  · exact actualHistExteriorLiftDegree432 ε 4 r (fun q K=>u q K J)
      (fun q K hK=>hu q K J (Or.inl hK)) p I hI
  · exact actualHistExteriorLiftDegree432 ε 4 I.card (fun q K=>u q K J)
      (fun q K _=>hu q K J (Or.inr hJ)) p I (by omega)

theorem actualHistTensorSourceLiftDegree432 (ε:ℤ)(r s:ℕ)(u:HistTensorSymbol)
    (hu:ActualHistTensorDegree432 r s u):ActualHistTensorDegree432 r (s+1) (histLiftSource ε u):=by
  intro p I J h
  rcases h with hI|hJ
  · exact actualHistExteriorLiftDegree432 ε 4 J.card (fun q K=>u q I K)
      (fun q K _=>hu q I K (Or.inl hI)) p J (by omega)
  · exact actualHistExteriorLiftDegree432 ε 4 s (fun q K=>u q I K)
      (fun q K hK=>hu q I K (Or.inr hK)) p J hJ

theorem actualHistTensorTargetContractDegree432 (ε:ℤ)(r s:ℕ)(u:HistTensorSymbol)
    (hu:ActualHistTensorDegree432 (r+1) s u):ActualHistTensorDegree432 r s (histContractTarget ε u):=by
  intro p I J h
  rcases h with hI|hJ
  · exact actualHistExteriorContractDegree432 ε 4 r (fun q K=>u q K J)
      (fun q K hK=>hu q K J (Or.inl hK)) p I hI
  · exact actualHistExteriorContractDegree432 ε 4 (I.card+1) (fun q K=>u q K J)
      (fun q K _=>hu q K J (Or.inr hJ)) p I (by omega)

theorem actualHistTensorSourceContractDegree432 (ε:ℤ)(r s:ℕ)(u:HistTensorSymbol)
    (hu:ActualHistTensorDegree432 r (s+1) u):ActualHistTensorDegree432 r s (histContractSource ε u):=by
  intro p I J h
  rcases h with hI|hJ
  · exact actualHistExteriorContractDegree432 ε 4 (J.card+1) (fun q K=>u q I K)
      (fun q K _=>hu q I K (Or.inl hI)) p J (by omega)
  · exact actualHistExteriorContractDegree432 ε 4 s (fun q K=>u q I K)
      (fun q K hK=>hu q I K (Or.inr hK)) p J hJ

/-- Actual single-target lift contracts back to same genuine tensor
on positive-degree closed input and actual local analytic domain. -/
theorem actualHistTensorTargetLiftContract432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (r s:ℕ)(hr:0<r)(u:HistTensorSymbol)(hd:ActualHistTensorDegree432 r s u)
    (ha:ActualHistTensorAnalytic432 D u)(hc:∀p∈D,∀I J,histContractTarget ε u p I J=0):
    ∀p∈D,∀I J,histContractTarget ε (histLiftTarget ε u) p I J=u p I J:=by
  intro p hp I J
  exact actualHistoryExteriorLiftFourContract432 ε hε D hDom r hr (fun q K=>u q K J)
    (fun q K hK=>hd q K J (Or.inl hK)) (fun K=>ha K J)
    (fun q hq K=>hc q hq K J) p hp I

theorem actualHistTensorSourceLiftContract432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (r s:ℕ)(hs:0<s)(u:HistTensorSymbol)(hd:ActualHistTensorDegree432 r s u)
    (ha:ActualHistTensorAnalytic432 D u)(hc:∀p∈D,∀I J,histContractSource ε u p I J=0):
    ∀p∈D,∀I J,histContractSource ε (histLiftSource ε u) p I J=u p I J:=by
  intro p hp I J
  exact actualHistoryExteriorLiftFourContract432 ε hε D hDom s hs (fun q K=>u q I K)
    (fun q K hK=>hd q I K (Or.inr hK)) (fun K=>ha I K)
    (fun q hq K=>hc q hq I K) p hp J

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistTensorTargetLiftContract432
#print axioms Step17Source.Occupied.HardTwo.actualHistTensorSourceLiftContract432
