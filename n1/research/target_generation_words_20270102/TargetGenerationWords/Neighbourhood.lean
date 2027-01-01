import TargetGenerationWords.Closed

/-! Isolate one test in an arbitrary open region, then enlarge its outside context by the other fields in the same word. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {α : Type} {p s : Word α} {e : α × Test} {D : Set Space}

def located (U : Set Space) (w : Word α) :=
  Disjoined w ∧ ∀ a ∈ w, tsupport a.2 ⊆ U

theorem isolate (ho : IsOpen U) (b : located U (p ++ e :: s)) :
    HasCompactSupport e.2 ∧ located U (p ++ s) ∧
    ∃ D : Set Space, IsOpen D ∧ tsupport e.2 ⊆ D ∧ D ⊆ U ∧ Beside D (p ++ s) := by
  obtain ⟨a,hc,h⟩ := Lower.Passage.slot.mp b.1
  have g := b.2
  simp only [List.forall_mem_append,List.forall_mem_cons] at g
  obtain ⟨i,j,k⟩ := g
  let Z := ⋃ x ∈ {x | x ∈ p ++ s}, tsupport x.2
  have cl : IsClosed Z := (p ++ s).finite_toSet.isClosed_biUnion fun _ _ => isClosed_tsupport _
  have sub : tsupport e.2 ⊆ U \ Z := by
    intro x hx
    refine ⟨j hx,fun hz => ?_⟩
    obtain ⟨y,yh,hy⟩ := Set.mem_iUnion₂.mp hz
    exact Set.disjoint_left.mp (h y yh) hx hy
  obtain ⟨D,o,d,u,_⟩ := exists_open_between_and_isCompact_closure hc.isCompact (ho.sdiff cl) sub
  refine ⟨hc,⟨a,List.forall_mem_append.mpr ⟨i,k⟩⟩,D,o,d,
    fun _ hx => (u (subset_closure hx)).1,a,fun x hx => ?_⟩
  exact Set.disjoint_left.mpr fun _ hy hz => (u hy).2 (Set.mem_iUnion₂.mpr ⟨x,hx,hz⟩)

def enclose (p s : Word α) (q : Context α) : Context α := (q.1 ++ p,s ++ q.2)

theorem enlarge {u v : Word V} {q : Context V} (a : located U (u ++ v))
    (b : Beside D (u ++ v)) (d : D ⊆ U) (c : Beside U (q.1 ++ q.2)) :
    Beside D ((enclose u v q).1 ++ (enclose u v q).2) := by
  have ins : Inside (⊤ : Submodule ℂ V) U (u ++ v) :=
    ⟨a.1,fun _ _ => Submodule.mem_top,a.2⟩
  have sep := Lower.Passage.insertWord c ins
  have k := (beside_shrink c d).2
  have l := b.2
  unfold enclose
  simp only [List.forall_mem_append] at k l
  constructor
  · simpa only [List.append_assoc] using sep
  · simp only [List.forall_mem_append]
    exact ⟨⟨k.1,l.1⟩,l.2,k.2⟩

end
end TargetGenerationWords

#print axioms TargetGenerationWords.located
#print axioms TargetGenerationWords.isolate
#print axioms TargetGenerationWords.enclose
#print axioms TargetGenerationWords.enlarge
