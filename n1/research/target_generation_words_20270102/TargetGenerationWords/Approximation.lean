import TargetGenerationWords.Contexts

/-! Closure on finite lists of valid outside contexts, with one approximating list for the entire batch. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
def admits (W : Word V → ℂ) (M : Submodule ℂ V) (U : Set Space) (F : Context V → ℂ) : Prop :=
  ∀ L : List (Context V), (∀ q ∈ L, Beside U (q.1 ++ q.2)) → ∀ ε : ℝ, 0 < ε →
    ∃ E : SumOf V, (∀ t ∈ E, Inside M U t.2) ∧ ∀ q ∈ L, ‖F q - poly W q E‖ ≤ ε

theorem term {w : Word V} (b : Inside M U w) : admits W M U (fun q => read W q w) := by
  intro L _ ε ep
  refine ⟨[(1,w)],by simpa using b,fun q _ => ?_⟩
  simpa [poly] using ep.le

theorem add (a : admits W M U F) (b : admits W M U G) :
    admits W M U (fun q => F q + G q) := by
  intro L h ε ep
  obtain ⟨E,i,e⟩ := a L h _ (half_pos ep)
  obtain ⟨D,j,d⟩ := b L h _ (half_pos ep)
  refine ⟨E ++ D,List.forall_mem_append.mpr ⟨i,j⟩,fun q hq => ?_⟩
  rw [show poly W q (E ++ D) = poly W q E + poly W q D by simp [poly],
    add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (e _ hq) (d _ hq)).trans_eq (add_halves ε))

theorem scale (a : admits W M U F) (c : ℂ) : admits W M U (fun q => c * F q) := by
  intro L h ε ep
  have p : 0 < ‖c‖+1 := by positivity
  obtain ⟨E,i,e⟩ := a L h _ (div_pos ep p)
  let D := E.map fun t => (c*t.1,t.2)
  refine ⟨D,fun z hz => ?_,fun q hq => ?_⟩
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact i t ht
  · have eq : poly W q D = c * poly W q E := by
      simp only [D,poly,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]
    rw [eq,← mul_sub,norm_mul]
    calc
      _ ≤ (‖c‖+1) * ‖F q - poly W q E‖ := by gcongr; linarith
      _ ≤ ε := (le_div_iff₀' p).mp (e q hq)

theorem sum {α : Type} (E : List α) (f : α → Context V → ℂ)
    (a : ∀ z ∈ E, admits W M U (f z)) :
    admits W M U (fun q => (E.map fun z => f z q).sum) := by
  induction E with
  | nil =>
    intro L _ ε ep
    exact ⟨[],by simp,fun _ _ => by simpa [poly] using ep.le⟩
  | cons z E ih =>
    exact add (a _ List.mem_cons_self) (ih fun t ht => a _ (List.mem_cons_of_mem _ ht))

end
end TargetGenerationWords

#print axioms TargetGenerationWords.admits
#print axioms TargetGenerationWords.term
#print axioms TargetGenerationWords.add
#print axioms TargetGenerationWords.scale
#print axioms TargetGenerationWords.sum
