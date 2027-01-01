import ActualHistoryAnalyticDivJointAnalytic432

/-! Actual recursive exterior lift preserves joint analytic
coefficient functions on the literal open evaluation/segment-stable
physical domain, and its exact contraction now needs only genuine
analytic input and closure, not a recursive analytic-bank premise.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Topology

theorem actualHistoryExteriorEvalAnalytic432 (D:Set HistMomentum)
    (hDom:ActualHistLiftLocalDomain432 D)(u:HistExteriorSymbol)
    (hu:ActualHistExteriorAnalytic432 D u)(a:Fin 4):
    ActualHistExteriorAnalytic432 D (fun p J=>u (Function.update p a 0) J):=by
  intro J p hp
  exact AnalyticAt.comp (g:=fun q:HistMomentum=>u q J) (f:=fun q:HistMomentum=>Function.update q a 0) (hu J _ (hDom.evaluation p hp a)) (actualHistoryZeroCoordinateEvalAnalytic432 a p)

/-- The literal actual histExteriorLift recursive function is joint
analytic whenever its genuine input is, using actual Div joint
analyticity at all points including struck zeros. -/
theorem actualHistoryExteriorLiftAnalytic432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)(d:ℕ)
    (u:HistExteriorSymbol)(hu:ActualHistExteriorAnalytic432 D u):
    ActualHistExteriorAnalytic432 D (histExteriorLift ε d u):=by
  induction d generalizing u with
  | zero=>intro J p hp; exact analyticAt_const
  | succ d ih=>
    by_cases hd:d<4
    · let a:Fin 4:=⟨d,hd⟩
      let u0:HistExteriorSymbol:=fun q J=>u (Function.update q a 0) J
      let v0:=histExteriorLift ε d u0
      have hu0:ActualHistExteriorAnalytic432 D u0:=
        actualHistoryExteriorEvalAnalytic432 D hDom u hu a
      have hv0:ActualHistExteriorAnalytic432 D v0:=ih u0 hu0
      have hcv0:=actualHistoryExteriorContractAnalytic432 ε d D v0 hv0
      intro I p hp
      rw [show (fun q=>histExteriorLift ε (d+1) u q I)=
          fun q=>if a∈I then (-1:ℂ)^(I.erase a).card*histAnalyticDiv ε a
            (fun z=>u z (I.erase a)-histExteriorContract ε d v0 z (I.erase a)) q
            else v0 q I by funext q; rw [histExteriorLift,dif_pos hd]]
      by_cases h:a∈I
      · simp only [h,if_true]
        have ha:AnalyticOnNhd ℂ
            (fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a)) D:=by
          intro q hq
          exact (hu _ q hq).sub (hcv0 _ q hq)
        exact analyticAt_const.mul (actualHistoryAnalyticDivJointAnalytic432 ε hε D hDom _ ha a p hp)
      · simp only [h,if_false]
        exact hv0 I p hp
    · intro I p hp
      rw [show (fun q=>histExteriorLift ε (d+1) u q I)=(fun _=>0) by
        funext q; rw [histExteriorLift,dif_neg hd]]
      exact analyticAt_const

/-- The recursive analytic bank is now supplied by the literal actual
lower evaluation lifts, not supplied as independent premise. -/
theorem actualHistoryLiftRecursiveAnalyticFromInput432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)(d:ℕ)
    (u:HistExteriorSymbol)(hu:ActualHistExteriorAnalytic432 D u):
    ActualHistLiftRecursiveAnalytic432 ε D d u:=by
  induction d generalizing u with
  | zero=>trivial
  | succ d ih=>
    by_cases hd:d<4
    · let a:Fin 4:=⟨d,hd⟩
      let u0:HistExteriorSymbol:=fun q J=>u (Function.update q a 0) J
      have hu0:ActualHistExteriorAnalytic432 D u0:=actualHistoryExteriorEvalAnalytic432 D hDom u hu a
      rw [ActualHistLiftRecursiveAnalytic432,dif_pos hd]
      exact ⟨hu,actualHistoryExteriorLiftAnalytic432 ε hε D hDom d u0 hu0,ih u0 hu0⟩
    · rw [ActualHistLiftRecursiveAnalytic432,dif_neg hd]
      trivial

/-- Exact literal four-axis C3 analytic lift is a right inverse on
positive degree closed input over the actual open local domain. -/
theorem actualHistoryExteriorLiftFourContract432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (r:ℕ)(hr:0<r)(u:HistExteriorSymbol)(hu:ActualHistDegreeSupported432 r u)
    (ha:ActualHistExteriorAnalytic432 D u)(hc:∀p∈D,∀J,histExteriorContract ε 4 u p J=0):
    ∀p∈D,∀J,histExteriorContract ε 4 (histExteriorLift ε 4 u) p J=u p J:=by
  have hBank:=actualHistoryLiftRecursiveAnalyticFromInput432 ε hε D hDom 4 u ha
  have hLine:=actualHistLiftLineReceiptsFromAnalytic432 ε D hDom 4 u hBank
  intro p hp J
  exact actualHistExteriorLiftContractLocal432 ε hε D hDom 4 r (by decide) hr u hu
    (fun q hq K _=>hc q hq K) hLine p hp J (fun b _=>b.isLt)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryExteriorLiftAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryExteriorLiftFourContract432
