import TargetReconstruction.VacuumSectors.Nodes

namespace TargetReconstruction.Donor

/-- Finite sums of invariant subspaces containing the successive generators exhaust the labels. -/
theorem levels : Levels := by
  rintro V _ _ o ⟨b, hb⟩
  choose W hW using fun n => o.finite (b n)
  let d (n : ℕ) := (Finset.range (n + 1)).sup W
  have incl {m n : ℕ} (h : m < n + 1) : W m ≤ d n :=
    Finset.le_sup (Finset.mem_range.mpr h)
  have mono : Monotone d := fun _ _ h =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  refine ⟨d, ?_, ?_, ?_⟩
  · haveI : ∀ n, FiniteDimensional ℂ (W n) := fun n => (hW n).1
    exact fun n => Submodule.finiteDimensional_finset_sup _ W
  · have ht : Submodule.span ℂ (Set.range b) ≤ iSup d := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact (le_iSup d n) (incl (Nat.lt_succ_self n) (hW n).2.1)
    rw [hb] at ht
    exact fun v => (Submodule.mem_iSup_of_directed d mono.directed_le).mp (ht Submodule.mem_top)
  · intro g n
    change d n ≤ (d n).comap (o.rot g)
    exact Finset.sup_le fun m hm v hv =>
      incl (Finset.mem_range.mp hm) ((hW m).2.2 g v hv)

end TargetReconstruction.Donor
