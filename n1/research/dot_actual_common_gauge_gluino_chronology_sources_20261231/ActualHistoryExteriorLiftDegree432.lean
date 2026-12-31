import ActualHistoryExteriorContractAlgebra432

/-! Literal degree support of the actual recursive histExteriorLift.
No analytic closure or coefficient estimate needed: an absent-degree
scalar integrand is exactly zero. This supplies the actual top-degree
receipt in the C3 double lift. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators

def ActualHistDegreeSupported432 (r:ℕ)(u:HistExteriorSymbol):Prop:=
  ∀p J,J.card≠r→u p J=0

theorem actualHistExteriorContractDegree432 (ε:ℤ)(d r:ℕ)
    (u:HistExteriorSymbol)(hu:ActualHistDegreeSupported432 (r+1) u):
    ActualHistDegreeSupported432 r (histExteriorContract ε d u):=by
  intro p J hJ
  unfold histExteriorContract
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha:a.val<d ∧ a∉J
  · have hc:(insert a J).card≠r+1:=by rw [Finset.card_insert_of_notMem ha.2]; omega
    simp [ha,hu p (insert a J) hc]
  · simp [ha]

theorem actualHistAnalyticDivZero432 (ε:ℤ)(a:Fin 4)(p:HistMomentum):
    histAnalyticDiv ε a (fun _=>0) p=0:=by
  simp [histAnalyticDiv,histMomentumPartial]

/-- Literal descending actual lift raises exterior degree by one. -/
theorem actualHistExteriorLiftDegree432 (ε:ℤ)(d r:ℕ)
    (u:HistExteriorSymbol)(hu:ActualHistDegreeSupported432 r u):
    ActualHistDegreeSupported432 (r+1) (histExteriorLift ε d u):=by
  induction d generalizing u with
  | zero=>intro p I hI; rfl
  | succ d ih=>
    intro p I hI
    by_cases hd:d<4
    · let a:Fin 4:=⟨d,hd⟩
      let u0:HistExteriorSymbol:=fun q J=>u (Function.update q a 0) J
      let v0:=histExteriorLift ε d u0
      have hu0:ActualHistDegreeSupported432 r u0:=by
        intro q J hJ
        exact hu _ J hJ
      have hv0:ActualHistDegreeSupported432 (r+1) v0:=ih u0 hu0
      have hcv0:=actualHistExteriorContractDegree432 ε d r v0 hv0
      rw [histExteriorLift]
      simp only [dif_pos hd]
      by_cases ha:a∈I
      · have hJ:(I.erase a).card≠r:=by
          have hc:=Finset.card_erase_add_one ha
          omega
        have hz:(fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a))=
            (fun _=>0):=by
          funext q
          rw [hu q (I.erase a) hJ,hcv0 q (I.erase a) hJ,sub_self]
        change (if a∈I then (-1:ℂ)^(I.erase a).card*histAnalyticDiv ε a
          (fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a)) p
          else v0 p I)=0
        rw [if_pos ha,hz,actualHistAnalyticDivZero432,mul_zero]
      · change (if a∈I then (-1:ℂ)^(I.erase a).card*histAnalyticDiv ε a
          (fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a)) p
          else v0 p I)=0
        rw [if_neg ha]
        exact hv0 p I hI
    · rw [histExteriorLift]
      simp [hd]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorLiftDegree432
