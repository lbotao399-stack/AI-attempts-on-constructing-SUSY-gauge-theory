import TargetGenerationWords.Neighbourhood

/-! A whole interior word can be lowered. Each new outside list is finite, but there is no bound on the length of a final replacement. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
theorem insert_located {p v s : Word V} {D : Set Space} (b : located U (p ++ s))
    (d : D ⊆ U) (a : Beside D (p ++ s)) (i : Inside M D v) :
    located U (p ++ v ++ s) := by
  have k := List.forall_mem_append.mp b.2
  refine ⟨Lower.Passage.insertWord a i,?_⟩
  exact List.forall_mem_append.mpr
    ⟨List.forall_mem_append.mpr ⟨k.1,(inside_grow i d).2.2⟩,k.2⟩

theorem read_enclose {α : Type} (T : Word α → ℂ) (q : Context α) (p w s : Word α) :
    read T (enclose p s q) w = read T q (p ++ w ++ s) := by
  simp only [read,enclose,List.append_assoc]

theorem fill (ho : IsOpen U) (s : Word V) {p : Word V} (a : located U (p ++ s))
    (b : LabelsIn M p) (g : ∀ e ∈ s, generated W M e.1) :
    admits W M U (fun q => read W q (p ++ s)) := by
  induction s generalizing p with
  | nil =>
    rw [List.append_nil] at a ⊢
    exact term ⟨a.1,b,a.2⟩
  | cons e s ih =>
    obtain ⟨hc,l,D,o,j,d,k⟩ := isolate ho a
    apply approximate
    intro L h ε ep
    have out : ∀ q ∈ L.map (enclose p s), Beside D (q.1 ++ q.2) := by
      intro q hq
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      exact enlarge l k d (h y hy)
    obtain ⟨E,i,r⟩ := g e List.mem_cons_self e.2 D hc o j _ out ε ep
    refine ⟨fun q => poly W (enclose p s q) E,expand E _ ?_,fun q hq => ?_⟩
    · intro z hz
      have pre : LabelsIn M (p ++ z.2) := List.forall_mem_append.mpr ⟨b,(i _ hz).2.1⟩
      simp only [read_enclose]
      exact ih (insert_located l d k (i _ hz)) pre fun x hx => g x (List.mem_cons_of_mem e hx)
    · have u := r _ (List.mem_map_of_mem hq)
      simpa only [read_enclose,List.append_assoc,List.cons_append,List.nil_append] using u

theorem lower_word {v : Word V} (ho : IsOpen U) (a : located U v)
    (g : ∀ e ∈ v, generated W M e.1) :
    admits W M U (fun q => read W q v) :=
  fill ho v (p := []) a (by simp [LabelsIn]) g

end
end TargetGenerationWords

#print axioms TargetGenerationWords.insert_located
#print axioms TargetGenerationWords.read_enclose
#print axioms TargetGenerationWords.fill
#print axioms TargetGenerationWords.lower_word
