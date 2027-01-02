import TargetThinAnnihilator.Survivors

/-! The no-event distance of the variation estimate on a distinct list. A lone coordinate uses the supplied cap. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def distances (K : ℕ) (P : List (Component N)) (i : Component N) : Finset ℕ :=
  insert K ((P.toFinset.erase i).image (fun j => 1 + distance i.1 j.1))

def nearest (K : ℕ) (P : List (Component N)) (i : Component N) : ℕ :=
  (distances K P i).min' (Finset.insert_nonempty ..)

theorem nearest_mem (K : ℕ) (P : List (Component N)) (i : Component N) :
    nearest K P i ∈ distances K P i := Finset.min'_mem ..

theorem nearest_pos {K : ℕ} (hK : 1 ≤ K) (P : List (Component N)) (i : Component N) :
    1 ≤ nearest K P i := by
  have h := nearest_mem K P i
  rcases Finset.mem_insert.mp h with he | he
  · rw [he]; exact hK
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    omega

theorem nearest_sub {P v : List (Component N)} (h : v.Sublist P) (K : ℕ) (i : Component N) :
    nearest K P i ≤ nearest K v i := by
  apply Finset.min'_le
  have he := nearest_mem K v i
  rcases Finset.mem_insert.mp he with hk | hm
  · exact Finset.mem_insert.mpr (.inl hk)
  obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hm
  refine Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨j, ?_, hj'⟩))
  obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hj
  exact Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hv))⟩

theorem nearest_lost {P v : List (Component N)} (h : preserves P v)
    {K : ℕ} (hK : 1 ≤ K) {i : Component N} (hi : i ∈ P) (hn : i ∉ v) :
    nearest K P i = 1 := by
  apply le_antisymm _ (nearest_pos hK P i)
  apply Finset.min'_le
  have hm : partner i ∈ P := Classical.byContradiction fun he => hn (h i hi he)
  refine Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨partner i,
    Finset.mem_erase.mpr ⟨partner_ne i, List.mem_toFinset.mpr hm⟩, ?_⟩))
  simp [partner, self_dist]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.distances
#print axioms TargetThinAnnihilator.nearest
#print axioms TargetThinAnnihilator.nearest_mem
#print axioms TargetThinAnnihilator.nearest_pos
#print axioms TargetThinAnnihilator.nearest_sub
#print axioms TargetThinAnnihilator.nearest_lost
