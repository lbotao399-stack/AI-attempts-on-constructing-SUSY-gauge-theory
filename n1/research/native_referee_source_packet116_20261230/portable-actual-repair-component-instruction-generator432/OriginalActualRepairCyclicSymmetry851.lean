import OriginalActualRepairColorSeparated851
import Mathlib.Tactic

/-! Actual normalized insertion cycle law respects both physical
translations of the cycle start and reversed displacement. Exact
positional recursion, not graph-uniform coloring. -/
namespace XuGap.ActualRepairColorWord851
noncomputable section

theorem cyclicProperReverse (w:List Color):
    CProper w.reverse↔CProper w:=by
  cases w with
  | nil=>rfl
  | cons a x=>
    rw [List.reverse_cons,←cyclicProperRotate]
    have h:=properReverse ((a::x)++[a])
    simpa [CProper,List.reverse_append,List.reverse_cons,List.append_assoc]
      using h

theorem CReverse (w:List Color):C w.reverse=C w:=by
  induction hn:w.length using Nat.strong_induction_on generalizing w with
  | h n ih=>
    by_cases hp:CProper w
    · have hpr:CProper w.reverse:=(cyclicProperReverse w).2 hp
      by_cases hle:w.length≤2
      · have hlr:w.reverse.length≤2:=by simpa using hle
        rw [C,if_pos hpr,if_pos hlr,C,if_pos hp,if_pos hle]
      · have hl:2<w.length:=by omega
        have hlr:2<w.reverse.length:=by simpa using hl
        rw [CwholeRec _ hlr hpr,CwholeRec _ hl hp,deletionsReverse,List.map_reverse,List.sum_reverse,List.map_map]
        congr 1
        apply List.map_congr_left
        intro z hz
        have hlen:=deletionLength w z hz
        exact ih z.length (by omega) z rfl
    · rw [Cbad _ (fun h=>hp ((cyclicProperReverse w).1 h)),Cbad _ hp]

theorem cycLawListInvariant (w v:List Color)(hLen:w.length=v.length)
    (hWeight:C w=C v):
    (C w:ℝ)/Zcyc w.length=(C v:ℝ)/Zcyc v.length:=by rw [hLen,hWeight]

theorem actualCyclicLawRotation (a:Color)(x:List Color):
    (C (a::x):ℝ)/Zcyc (a::x).length=(C (x++[a]):ℝ)/Zcyc (x++[a]).length:=by
  apply cycLawListInvariant
  · simp
  · exact Crotate a x

theorem actualCyclicLawReverse (w:List Color):
    (C w.reverse:ℝ)/Zcyc w.reverse.length=(C w:ℝ)/Zcyc w.length:=by
  apply cycLawListInvariant
  · simp
  · exact CReverse w

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.cyclicProperReverse
#print axioms XuGap.ActualRepairColorWord851.CReverse
#print axioms XuGap.ActualRepairColorWord851.actualCyclicLawRotation
#print axioms XuGap.ActualRepairColorWord851.actualCyclicLawReverse
