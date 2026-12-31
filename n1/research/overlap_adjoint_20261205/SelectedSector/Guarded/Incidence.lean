import Guarded.Fibers
import PhysicalKeys.Intersection

/-! A failed raw selection is incident to its original blocking seed. Repeated representatives cannot occur on separate components of the query graph. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {J T Seed Ω : Type} {n : ℕ} (blocked : Seed → Finset T)
    (g : Fin n → Record T J) (inner rare : J → Ω → ℝ) (x : Ω) (p : picks g)
    (nz : weight blocked g inner rare x p ≠ 0)
    (loc : J → T) (keep : ∀ i j, j ∈ (g i).guards → loc j ∈ (g i).query)

include nz in
theorem failed_seed {i : Fin n} (fail : p i = none) :
    ∃ s : Seed, ∃ y ∈ (g i).query, y ∈ blocked s := by
  have pos := Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ _)
  simp only [fail] at pos
  exact failed blocked _ inner rare x pos

include keep in
theorem records_edge {j : J} {i : Fin n} (r : representative (g i) (p i) = some j) :
    loc j ∈ (g i).query := by
  apply keep
  generalize p i = b at r
  rcases b with _|(_|a) <;> simp [representative] at r
  rw [← r]
  exact List.get_mem _ _

include keep in
theorem shared_event {j : J} {i k : Fin n}
    (r : representative (g i) (p i) = some j) (s : representative (g k) (p k) = some j) :
    component (fun u => (g u).query) i = component (fun u => (g u).query) k :=
  Quot.sound (r := touch (fun u => (g u).query))
    (Finset.not_disjoint_iff.mpr ⟨loc j,records_edge g p loc keep r,records_edge g p loc keep s⟩)

variable [DecidableEq J]

include nz in
theorem no_free_defect (pre : Finset J)
    (noneOld : Disjoint (guards g) pre)
    (noNew : fresh g pre p = ∅)
    (noSeed : ∀ i, remote blocked (g i)) :
    ∀ i, p i = some none := by
  have ne : ¬ (edges g p).Nonempty := by
    rintro ⟨u,hu⟩
    have hh : u ∈ fresh g pre p := Finset.mem_sdiff.mpr
      ⟨hu,Finset.disjoint_left.mp noneOld (covered g p hu)⟩
    simp [noNew] at hh
  intro i
  rcases h : p i with _|(_|a)
  · obtain ⟨s,y,e,b⟩ := failed_seed blocked g inner rare x p nz h
    exact (Finset.disjoint_left.mp (noSeed i s) e b).elim
  · rfl
  · exact (ne ((nonempty g p).mpr ⟨i,a,h⟩)).elim

end
end XuGap.Guarded
#print axioms XuGap.Guarded.failed_seed
#print axioms XuGap.Guarded.records_edge
#print axioms XuGap.Guarded.shared_event
#print axioms XuGap.Guarded.no_free_defect
