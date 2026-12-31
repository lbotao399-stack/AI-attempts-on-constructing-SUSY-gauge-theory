import ActualHistoryExteriorLiftAnalyticLineReceipts432
import ActualHistoryTensorExteriorLift432

/-! Missing degree-zero target contraction for the literal hard
one-Bianchi C. Unlike the positive-degree generic lemma, the
d=0 recursion needs vanishing on the actual zero-prefix slice.
No division at origin, no new lift. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators

def actualHistDegreeZeroPrefixVanishing432 (d:ℕ)(D:Set HistMomentum)
    (u:HistExteriorSymbol):Prop:=
  ∀p∈D,(∀i:Fin 4,i.val<d→p i=0)→u p ∅=0

theorem actualHistExteriorDegreeZeroLiftContract432
    (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (d:ℕ)(hd:d≤4)(u:HistExteriorSymbol)
    (hu:ActualHistDegreeSupported432 0 u)
    (hzero:actualHistDegreeZeroPrefixVanishing432 d D u)
    (hLine:ActualHistLiftLineReceipts432 ε D d u):
    ∀p∈D,∀J:Finset(Fin 4),(∀b∈J,b.val<d)→
      histExteriorContract ε d (histExteriorLift ε d u) p J=u p J:=by
  induction d generalizing u with
  | zero=>
    intro p hp J hJ
    have hEmpty:J=∅:=Finset.eq_empty_iff_forall_notMem.mpr
      (fun b hb=>Nat.not_lt_zero _ (hJ b hb))
    subst J
    have hz:=hzero p hp (fun i hi=>False.elim (Nat.not_lt_zero _ hi))
    simp [histExteriorContract,hz]
  | succ d ih=>
    have hd':d<4:=by omega
    let a:Fin 4:=⟨d,hd'⟩
    let u0:HistExteriorSymbol:=fun q J=>u (Function.update q a 0) J
    rw [ActualHistLiftLineReceipts432,dif_pos hd'] at hLine
    have hu0:ActualHistDegreeSupported432 0 u0:=fun q J hJ=>hu _ J hJ
    have hz0:actualHistDegreeZeroPrefixVanishing432 d D u0:=by
      intro q hq hpre
      apply hzero _ (hDom.evaluation q hq a)
      intro i hi
      by_cases he:i=a
      · subst i;simp
      · rw [Function.update_noteq he]
        apply hpre i
        have hne:i.val≠d:=fun e=>he (Fin.ext e)
        omega
    have hInd:=ih (by omega) u0 hu0 hz0 hLine.2.2
    intro p hp J hJ
    by_cases hEmpty:J=∅
    · subst J
      have hnone:∀b∈(∅:Finset(Fin 4)),b.val<d:=by simp
      have hLower0:histExteriorContract ε d (actualHistExteriorEvalLower432 ε d hd' u)
          (Function.update p a 0) ∅=u (Function.update p a 0) ∅:=by
        have h:=hInd (Function.update p a 0) (hDom.evaluation p hp a) ∅ hnone
        simpa [u0,actualHistExteriorEvalLower432,Function.update_idem] using h
      obtain ⟨hD,hC⟩:=hLine.1 p hp ∅ hnone
      exact actualHistExteriorLiftNoMaxContract432 ε hε d hd' u p ∅ hnone
        (hDom.strip p hp a) hLower0 hD hC
    · have hcard:J.card≠0:=fun h=>hEmpty (Finset.card_eq_zero.mp h)
      have hU:=hu p J hcard
      have hV:ActualHistDegreeSupported432 1 (histExteriorLift ε (d+1) u):=
        actualHistExteriorLiftDegree432 ε (d+1) 0 u hu
      have hC:histExteriorContract ε (d+1) (histExteriorLift ε (d+1) u) p J=0:=
        actualHistExteriorContractDegree432 ε (d+1) 0 _ hV p J hcard
      rw [hC,hU]

theorem actualHistExteriorDegreeZeroFourContract432
    (ε:ℤ)(hε:ε=1 ∨ ε= -1)(D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (u:HistExteriorSymbol)(hu:ActualHistDegreeSupported432 0 u)
    (hzero:u 0 ∅=0)(hLine:ActualHistLiftLineReceipts432 ε D 4 u):
    ∀p∈D,∀J,histExteriorContract ε 4 (histExteriorLift ε 4 u) p J=u p J:=by
  apply actualHistExteriorDegreeZeroLiftContract432 ε hε D hDom 4 (by decide) u hu
  · intro p _ hpre
    have hp:p=0:=by funext i;exact hpre i i.isLt
    rw [hp,hzero]
  · exact hLine
  · intro b _;exact b.isLt

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorDegreeZeroFourContract432
