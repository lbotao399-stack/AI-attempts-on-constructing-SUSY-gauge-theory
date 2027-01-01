import SectorGap.ReverseRows

/-!
# One multiplier at every weight

A nonzero column in any one table fixes the multiplier for
the entire filtration. If every column vanishes, zero works
throughout. This uses exact equations after the limits.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes
namespace SectorGap.ReverseWard
open Dipole

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {n : Names}

theorem restrict (B : Built S G o M) (h : HasNames n M)
    {k m : ℕ} (l : k ≤ m) {b : ℝ} (p : Table o n M m b) : Table o n M k b :=
  (complete_table B h k b).mpr fun V hV =>
    (complete_table B h m b).mp p V (labelDim_mono l hV)

theorem unique {k : ℕ} {i : Row k} (hi : M.read (column n k i) ≠ 0)
    {b c : ℝ} (p : Table o n M k b) (q : Table o n M k c) : b = c :=
  Complex.ofReal_injective (smul_left_injective ℂ hi ((p i).symm.trans (q i)))

theorem compatible (B : Built S G o M) (h : HasNames n M)
    (t : ∀ k, ∃ b, Table o n M k b) : ∃ b, ∀ k, Table o n M k b := by
  by_cases a : ∃ k i, M.read (column n k i) ≠ 0
  · obtain ⟨k,i,hi⟩ := a
    obtain ⟨b,hb⟩ := t k
    refine ⟨b,fun m => ?_⟩
    obtain ⟨c,hc⟩ := t (max k m)
    obtain rfl := unique hi hb (restrict B h (le_max_left k m) hc)
    exact restrict B h (le_max_right k m) hc
  push_neg at a
  refine ⟨0,fun k i => ?_⟩
  obtain ⟨b,hb⟩ := t k
  rw [hb i,a k i,smul_zero,smul_zero]

theorem all_weights (B : Built S G o M) (h : HasNames n M) :
    (∀ k, ∃ b, Table o n M k b) ↔ ∃ b, ∀ V, At M.T V b := by
  constructor
  · intro t
    obtain ⟨b,hb⟩ := compatible B h t
    refine ⟨b,fun V => ?_⟩
    obtain ⟨U,rfl⟩ := B.onto V
    obtain ⟨k,hk⟩ := label_exists_dim U
    exact (complete_table B h k b).mp (hb k) U hk
  rintro ⟨b,hb⟩ k
  exact ⟨b,(complete_table B h k b).mpr fun _ _ => hb _⟩

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.restrict
#print axioms SectorGap.ReverseWard.unique
#print axioms SectorGap.ReverseWard.compatible
#print axioms SectorGap.ReverseWard.all_weights
