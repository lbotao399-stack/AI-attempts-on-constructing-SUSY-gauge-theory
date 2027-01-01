import TargetGenerationWords.Cycle
import TargetReconstruction.Periodic.EnergyWords
import TargetReconstruction.Periodic.CellUnit

/-! Disjoint words in a time half-space. No chronological ordering within a half-space is required. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
def future {α : Type} (w : Word α) : Prop :=
  Disjoined w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, 0 < x 3

def past {α : Type} (w : Word α) : Prop :=
  Disjoined w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, x 3 < 0

theorem reflect_disjoint (o : Ops V) {w : Word V} (b : Disjoined w) :
    Disjoined (rf o w) := by
  let g := fun e : V × Test => (o.star e.1,mirrorT 3 e.2)
  have c : Disjoined (w.map g) := by
    constructor
    · intro e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact compact_refl (b.1 _ hp)
    · rw [List.pairwise_map]
      exact b.2.imp fun a => Set.disjoint_left.mpr fun _ hx hy =>
        Set.disjoint_left.mp a (refl_supp hx) (refl_supp hy)
  exact by_tests c ((List.reverse_perm _).symm.map Prod.snd)

theorem to_past (o : Ops V) {w : Word V} (b : future w) : past (rf o w) := by
  refine ⟨reflect_disjoint _ b.1,fun e he x hx => ?_⟩
  obtain ⟨a,ha,y,hy,h⟩ := rf_supp he hx
  rw [h]
  exact neg_neg_of_pos (b.2 a ha y hy)

theorem to_future (o : Ops V) {w : Word V} (b : past w) : future (rf o w) := by
  refine ⟨reflect_disjoint _ b.1,fun e he x hx => ?_⟩
  obtain ⟨a,ha,y,hy,h⟩ := rf_supp he hx
  rw [h]
  exact neg_pos.mpr (b.2 a ha y hy)

theorem join {α : Type} {u w : Word α} (a : future u) (b : past w) : Disjoined (u ++ w) := by
  constructor
  · intro e he
    exact (List.mem_append.mp he).elim (a.1.1 e) (b.1.1 e)
  · exact List.pairwise_append.mpr ⟨a.1.2,b.1.2,fun x hx y hy =>
      Set.disjoint_left.mpr fun t hu hv => (a.2 x hx t hu).asymm (b.2 y hy t hv)⟩

theorem mirror_twice (o : Ops V) (w : Word V) :
    rf o (rf o w) = w.map fun e => (o.star (o.star e.1),e.2) := by
  simp [rf,List.map_reverse,Function.comp_def,Cell.mirrorT_mirrorT]

end
end TargetGenerationWords

#print axioms TargetGenerationWords.future
#print axioms TargetGenerationWords.past
#print axioms TargetGenerationWords.reflect_disjoint
#print axioms TargetGenerationWords.to_past
#print axioms TargetGenerationWords.to_future
#print axioms TargetGenerationWords.join
#print axioms TargetGenerationWords.mirror_twice
