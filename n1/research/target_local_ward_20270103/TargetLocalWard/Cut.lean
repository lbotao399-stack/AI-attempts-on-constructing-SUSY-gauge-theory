import TargetLocalWard.Shape

/-! A patch may have far more than N links. It suffices that each coordinate projection of its starting sites omit one value in its own direction. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
theorem lift_from_start {P : Set (Edge N)} {b : Lattice N}
    (h : ∀ e ∈ P, e.1 e.2 ≠ b e.2) : Lifted P := by
  apply lifted_of_misses (b:=fun i => b i + 1)
  intro e he
  simpa [unitStep] using h e he

theorem lift_box {P : Set (Edge N)} (A : Fin 4 → Finset (ZMod N.val))
    (hA : ∀ i, (A i).card < N.val)
    (h : ∀ e ∈ P, e.1 e.2 ∈ A e.2) : Lifted P := by
  classical
  have exists_cut (i : Fin 4) : ∃ b : ZMod N.val, b ∉ A i := by
    by_contra! hh
    have hu : A i = Finset.univ := Finset.eq_univ_of_forall hh
    have bad := hA i
    simp only [hu,Finset.card_univ,ZMod.card,lt_self_iff_false] at bad
  choose b hb using exists_cut
  apply lift_from_start (b:=b)
  intro e he heq
  exact hb e.2 (heq ▸ h e he)

theorem lift_interval {P : Set (Edge N)} (b : Lattice N) (n : ℕ) (hn : n < N.val)
    (h : ∀ e ∈ P, (e.1 e.2 - b e.2).val < n) : Lifted P := by
  classical
  apply lift_box (fun i => (Finset.range n).image fun j : ℕ => b i + (j : ZMod N.val))
    (fun i => lt_of_le_of_lt Finset.card_image_le (by simpa))
  intro e he
  refine Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (h e he),?_⟩
  rw [ZMod.natCast_zmod_val,add_sub_cancel]

end
end TargetLocalWard

#print axioms TargetLocalWard.lift_from_start
#print axioms TargetLocalWard.lift_box
#print axioms TargetLocalWard.lift_interval
