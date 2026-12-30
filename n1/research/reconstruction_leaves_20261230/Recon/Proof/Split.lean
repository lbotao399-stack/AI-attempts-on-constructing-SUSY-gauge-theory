import Recon.Proof.WordTools

/-! # Node `Split`: an invariant polynomial is a part of small dimension and a rest in `Hi` -/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

theorem split : Split := fun N x hx => by
  have hd : Disjoint (Set.Icc 1 N) ({0} ∪ Set.Ioi N) := Set.disjoint_left.2 fun k hk h => by
    rcases h with h | h
    · rw [Set.mem_singleton_iff] at h; have := hk.1; omega
    · exact absurd hk.2 (not_le.2 h)
  have hu : x ∈ Wd (Set.Icc 1 N ∪ ({0} ∪ Set.Ioi N)) := Wd_mono (fun k _ => by
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioi]; omega) hx.1
  rw [wd_union] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
  refine ⟨a, ?_, by rw [hi_eq, add_sub_cancel_left]; exact hb⟩
  rw [low_eq]
  refine ⟨ha, inv_iff.2 fun R => sub_eq_zero.1 (Submodule.disjoint_def.1 (wd_disjoint hd) _ (sub_mem (wd_colour _ ha) ha) ?_)⟩
  have e : colour R (a + b) = a + b := inv_iff.1 hx.2 R
  have : colour R a - a = b - colour R b := by rw [map_add] at e; rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
  rw [this]
  exact sub_mem hb (wd_colour _ hb)

example : Split := split

end Recon.Free
#print axioms Recon.Free.split
