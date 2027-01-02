import ActualOldComparisonOwnedSurvivorFirst432
import Mathlib.Tactic

/-! The actual original comparison owner is the first same-sign
occurrence in the COMPLETE ordered raw comparison list, not the
first surviving local term or a chosen projection callback.
Restricting to a component preserves this owner exactly when
all occurrences of that same sign are retained. Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {F Read Chart Region:Type}[Fintype F][DecidableEq F][LinearOrder F]

theorem actualExplicitComparisonSurvivorFirstFilteredHeadJan02
    (w:ActualOldOwnedPricedWord432 F Read Chart Region)(a:SignedSlot F)(ha:a∈w.value.raw):
    (w.letters.filter (fun q=>q.2=a)).head?=
      some (w.letters.get (actualOldComparisonSurvivorFirst432 w a ha)):=by
  classical
  let i:=actualOldComparisonSurvivorFirst432 w a ha
  have hi:(w.letters.get i).2=a:=actualOldComparisonSurvivorFirst_mem432 w a ha
  have hnil:(w.letters.take i.val).filter (fun q=>q.2=a)=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    obtain ⟨hpre,hs⟩:=List.mem_filter.mp hq
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hpre
    have hj0:j.val<i.val:=lt_of_lt_of_le j.isLt (List.length_take_le _ _)
    let l:Fin w.letters.length:=⟨j.val,hj0.trans i.isLt⟩
    have hl:w.letters.get l=q:=by
      simpa [l,List.getElem_take] using hj
    have hle:=actualOldComparisonSurvivorFirst_le432 w a ha l (by rw [hl]; exact of_decide_eq_true hs)
    exact (not_lt_of_ge hle) (by exact hj0)
  rw [←List.take_append_drop i.val w.letters,List.filter_append,hnil,List.nil_append,
    List.drop_eq_getElem_cons i.isLt]
  simp [hi]

theorem actualExplicitComparisonSurvivorRegionEqOfFilteredJan02
    (w w':ActualOldOwnedPricedWord432 F Read Chart Region)(a:SignedSlot F)
    (ha:a∈w.value.raw)(ha':a∈w'.value.raw)
    (h:w.letters.filter (fun q=>q.2=a)=w'.letters.filter (fun q=>q.2=a)):
    actualOldComparisonSurvivorRegion432 w a ha=
      actualOldComparisonSurvivorRegion432 w' a ha':=by
  have hh:=congrArg List.head? h
  rw [actualExplicitComparisonSurvivorFirstFilteredHeadJan02 w a ha,
    actualExplicitComparisonSurvivorFirstFilteredHeadJan02 w' a ha'] at hh
  exact congrArg Prod.fst (Option.some.inj hh)

end Step17Source.Occupied.Marked
