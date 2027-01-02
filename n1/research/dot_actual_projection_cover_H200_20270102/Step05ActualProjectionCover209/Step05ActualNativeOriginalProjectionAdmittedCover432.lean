import Step05ActualNativeOriginalProjectionCoverOrigin432
import Step05ActualNativeOriginalProjectionWeightedCover432

/-! Actual original admitted nonempty spin history automatically pays
the head order, odd widths and total width guards, hence the same
literal P(0) and weighted absolute cover. No extra geometry callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped BigOperators

theorem rawTopNativeOriginalSpinWidthPositive432(steps:List ActualOrdinaryHistoryStep):
    0<actualOldOrdinarySpinWidthLiteral432 steps:=by
  induction steps with
  | nil=>norm_num [actualOldOrdinarySpinWidthLiteral432]
  | cons s tail ih=>exact Nat.mul_pos s.hL ih

theorem rawTopNativeOriginalSpinAdmittedGuards432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (h:ActualOldOrdinarySpinAdmitted432 (s::tail)):
    1≤s.J-1 ∧(∀a∈s::tail,a.L%2=1)∧1<actualOldOrdinarySpinWidthLiteral432 (s::tail):=by
  have hHead:3≤s.L∧2≤s.J:=by
    cases tail with
    | nil=>exact ⟨h.2.1,h.2.2⟩
    | cons t ts=>exact ⟨h.2.1,h.2.2.1⟩
  have hOddAll(steps:List ActualOrdinaryHistoryStep)(hA:ActualOldOrdinarySpinAdmitted432 steps):
      ∀a∈steps,a.L%2=1:=by
    induction steps with
    | nil=>simp
    | cons t ts ih=>
      cases ts with
      | nil=>
        intro a ha
        have he:a=t:=by simpa using ha
        subst a
        exact hA.1
      | cons u us=>
        intro a ha
        rcases List.mem_cons.mp ha with ha|ha
        · subst a;exact hA.1
        · exact ih hA.2.2.2.2.2 a ha
  have ho:=hOddAll (s::tail) h
  refine ⟨by omega,ho,?_⟩
  change 1<s.L*actualOldOrdinarySpinWidthLiteral432 tail
  have hW:=rawTopNativeOriginalSpinWidthPositive432 tail
  exact (by omega:1<s.L).trans_le (Nat.le_mul_of_pos_right s.L hW)

theorem rawTopNativeOriginalProjectionAdmittedCover432(J:ℕ):
    ∃η B:ℝ,0<η∧0<B∧∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→∀i j:Fin 4,
      (∀z:LiftVector,‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖≤
        B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
      HasSum (fun z:LiftVector=>rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z)
        (((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryPaperGammaFive432)) i j):=by
  obtain ⟨η,B,hη,hB,h⟩:=rawTopNativeOriginalProjectionCoverOrigin432 J
  refine ⟨η,B,hη,hB,?_⟩
  intro s tail hJ hAd i j
  obtain ⟨hm,ho,hM⟩:=rawTopNativeOriginalSpinAdmittedGuards432 s tail hAd
  exact h s tail hJ hAd hm ho hM i j

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalSpinAdmittedGuards432
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalProjectionAdmittedCover432
