import Guarded.Selections

/-! Physical events form a set, although occurrences, their coefficients and all ordered guard positions retain their multiplicities. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)
variable [DecidableEq J]

def guards := Finset.univ.biUnion fun i => (g i).guards.toFinset

def edges (b : picks g) :=
  Finset.univ.biUnion fun i => (representative (g i) (b i)).toFinset

theorem mem_edges (b : picks g) (j : J) :
    j ∈ edges g b ↔ ∃ i, representative (g i) (b i) = some j := by
  simp only [edges,Finset.mem_biUnion,Option.mem_toFinset,Finset.mem_univ,true_and]
  rfl

theorem covered (b : picks g) : edges g b ⊆ guards g := by
  intro j hj
  obtain ⟨i,h⟩ := (mem_edges g b j).mp hj
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,List.mem_toFinset.mpr ?_⟩
  generalize b i = r at h
  rcases r with _|(_|a) <;> simp [representative] at h
  rw [← h]
  exact List.get_mem _ _

theorem simultaneous {E : J → Prop} (vanish : ∀ j, ¬ E j → rare j x = 1)
    (b : picks g) (nz : weight blocked g inner rare x b ≠ 0) :
    ∀ j ∈ edges g b, E j := by
  intro j hj
  obtain ⟨i,h⟩ := (mem_edges g b j).mp hj
  exact event blocked (g i) inner rare x vanish (b i)
    ((Finset.prod_ne_zero_iff.mp nz) i (Finset.mem_univ _)) j h

theorem nonempty (b : picks g) :
    (edges g b).Nonempty ↔ ∃ i j, b i = some (some j) := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,h⟩ := (mem_edges g b j).mp hj
    refine ⟨i,?_⟩
    generalize b i = r at *
    rcases r with _|(_|a) <;> simp [representative] at *
  · rintro ⟨i,a,h⟩
    exact ⟨(g i).guards.get a,(mem_edges g b _).mpr ⟨i,by rw [h];rfl⟩⟩

end
end XuGap.Guarded
#print axioms XuGap.Guarded.guards
#print axioms XuGap.Guarded.edges
#print axioms XuGap.Guarded.mem_edges
#print axioms XuGap.Guarded.covered
#print axioms XuGap.Guarded.simultaneous
#print axioms XuGap.Guarded.nonempty
