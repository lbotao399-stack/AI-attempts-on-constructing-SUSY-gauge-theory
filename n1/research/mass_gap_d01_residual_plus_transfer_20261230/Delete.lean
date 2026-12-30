import LatticeDag.Bounds

/-! Removing any occurrence keeps the same allocation of cells. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {A : Finset Label} {k r : ℕ} {δ ℓ : ℝ} {B : Finset (Fin 4 → ℤ)}
variable {s w : Word}

theorem filled_perm (h : Filled A k r δ ℓ δ B w) (e : w.Perm s) :
    Filled A k r δ ℓ δ B s := by
  obtain ⟨c,hc,eq⟩ := h
  exact ⟨c,hc,(Multiset.coe_eq_coe.2 e).symm.trans eq⟩

theorem filled_drop {p : Mark} (h : Filled A k r δ ℓ δ B (p :: w)) :
    Filled A k r δ ℓ δ B w := by
  classical
  obtain ⟨c,hc,eq⟩ := h
  have hp : p ∈ ((p :: w : Word) : Multiset Mark) := by simp
  rw [eq, Finset.mem_sum] at hp
  obtain ⟨n,hn,hp⟩ := hp
  obtain ⟨u,v,ha⟩ := List.append_of_mem (show p ∈ c n from hp)
  let b := fun m => if m = n then u ++ v else c m
  refine ⟨b,?_,?_⟩
  · intro m hm
    by_cases e : m = n
    · subst m
      have sub : (u ++ v).Sublist (c n) := by
        rw [ha]
        exact (List.Sublist.cons p (List.Sublist.refl v)).append_left u
      simpa [b] using (hc n hn).sublist sub
    · simpa [b,e] using hc m hm
  · have rest : ∑ m ∈ B.erase n, (b m : Multiset Mark) =
        ∑ m ∈ B.erase n, (c m : Multiset Mark) :=
      Finset.sum_congr rfl fun m hm => by simp [b,(Finset.mem_erase.1 hm).1]
    rw [← Finset.sum_erase_add _ _ hn] at eq ⊢
    rw [rest, show b n = u ++ v by simp [b]]
    have ee : Multiset.cons p ((u ++ v : Word) : Multiset Mark) = (c n : Multiset Mark) := by
      rw [ha]
      exact Multiset.coe_eq_coe.2 (List.perm_middle.symm)
    apply (Multiset.cons_inj_right p).mp
    rw [← Multiset.add_cons,ee]
    exact eq

theorem filled_sub (h : Filled A k r δ ℓ δ B w) (hs : s.Sublist w) :
    Filled A k r δ ℓ δ B s := by
  suffices ∀ u : Word, Filled A k r δ ℓ δ B (u ++ w) →
      Filled A k r δ ℓ δ B (u ++ s) from this [] h
  clear h
  induction hs with
  | slnil => exact fun _ e => e
  | cons p _ ih =>
    intro u h
    exact ih u (filled_drop (filled_perm h List.perm_middle))
  | cons₂ p _ ih =>
    intro u h
    simpa using ih (u ++ [p]) (by simpa using h)

theorem fewer_derivatives {r' : ℕ} (h : Filled A k r δ ℓ δ B w) (hr : r' ≤ r) :
    Filled A k r' δ ℓ δ B w := by
  obtain ⟨c,hc,eq⟩ := h
  exact ⟨c,fun n hn => (hc n hn).mono hr (Set.Subset.refl _),eq⟩

theorem filled_unit (h : Filled A k r δ ℓ δ B w) {p : Mark} (hp : p ∈ w) :
    ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1 := by
  obtain ⟨c,hc,eq⟩ := h
  have h : p ∈ (w : Multiset Mark) := hp
  rw [eq, Finset.mem_sum] at h
  obtain ⟨n,hn,h⟩ := h
  exact (hc n hn).norm p h

#print axioms MassLift.filled_perm
#print axioms MassLift.filled_drop
#print axioms MassLift.filled_sub
#print axioms MassLift.fewer_derivatives
#print axioms MassLift.filled_unit

end MassLift
end
