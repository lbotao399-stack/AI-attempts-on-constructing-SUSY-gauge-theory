import Step05ActualNativeLiftedDescriptorPeriodization432

/-! Exact old compact leaf numbered coefficient stabilizes on every
fixed finite integer-cover word and literal numbered labels once
periods exceed their actual finite coordinate support. No limit
or fitted replacement of the original physical leaf. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

theorem rawTopNativeLiftedCoordinateListBound432(ds:List LiftVector):
    ∃P:ℕ,∀z∈ds,∀a:Fin 4,|z a|≤(P:ℤ):=by
  induction ds with
  | nil=>exact ⟨0,by simp⟩
  | cons z ds ih=>
    obtain ⟨P,hP⟩:=ih
    let D:=∑a:Fin 4,(z a).natAbs
    refine ⟨P+D,?_⟩
    intro w hw a
    rcases List.mem_cons.mp hw with h|hw
    · subst w
      have ha:(z a).natAbs≤D:=by
        unfold D
        exact Finset.single_le_sum (f:=fun b:Fin 4=>(z b).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
      rw [←Int.natCast_natAbs]
      exact_mod_cast ha.trans (Nat.le_add_left D P)
    · exact (hP w hw a).trans (by exact_mod_cast Nat.le_add_right P D)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedCoordinateListBound432
