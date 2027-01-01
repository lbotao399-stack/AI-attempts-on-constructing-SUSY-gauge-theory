import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! The exact numbered inclusion/exclusion polarization sum vanishes
if one specified input slot is absent from the true local read.
Works even when other numbered input labels coincide. This generic
finite cancellation is later supplied by actual physical path support. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativePolarAbsentSlot432{k:ℕ}(s:Fin k)(P:Finset (Fin k)→ℝ)
    (hP:∀A:Finset (Fin k),s∉A→P (insert s A)=P A):
    ∑A:Finset (Fin k),(-1:ℝ)^(k-A.card)*P A=0:=by
  classical
  let U:Finset (Finset (Fin k)):=Finset.univ
  let V:=U.filter (fun A=>s∉A)
  let W:=U.filter (fun A=>s∈A)
  let F:=fun A:Finset (Fin k)=>(-1:ℝ)^(k-A.card)*P A
  have hV(A:Finset (Fin k)):A∈V↔s∉A:=by simp [V,U]
  have hW(A:Finset (Fin k)):A∈W↔s∈A:=by simp [W,U]
  have hImage:V.image (insert s)=W:=by
    ext A
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp h
      exact (hW _).mpr (Finset.mem_insert_self _ _)
    · intro h
      have hs:s∈A:=(hW _).mp h
      exact Finset.mem_image.mpr ⟨A.erase s,(hV _).mpr (Finset.notMem_erase _ _),Finset.insert_erase hs⟩
  have hInj:Set.InjOn (insert s) (↑V:Set (Finset (Fin k))):=by
    intro A ha B hb h
    have ha':s∉A:=(hV A).mp ha
    have hb':s∉B:=(hV B).mp hb
    have he:=congrArg (fun t:Finset (Fin k)=>t.erase s) h
    simpa [Finset.erase_insert,ha',hb'] using he
  have hSign(A:Finset (Fin k))(ha:A∈V):F (insert s A)=-F A:=by
    have hs:s∉A:=(hV _).mp ha
    have hcard:(insert s A).card=A.card+1:=Finset.card_insert_of_notMem hs
    have hle:(insert s A).card≤k:=by
      have hh:=Finset.card_le_univ (insert s A)
      simpa using hh
    have hExp:k-A.card=(k-(insert s A).card)+1:=by omega
    unfold F
    rw [hP A hs,hExp,pow_succ]
    ring
  have hSum:∑A∈W,F A=-(∑A∈V,F A):=by
    rw [←hImage,Finset.sum_image hInj]
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hSign
  have hsplit:∑A∈V,F A+∑A∈W,F A=∑A∈U,F A:=by
    unfold V W
    simpa only [not_not] using Finset.sum_filter_add_sum_filter_not U (fun A=>s∉A) F
  rw [hSum,add_neg_cancel] at hsplit
  exact hsplit.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePolarAbsentSlot432
