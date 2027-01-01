import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.WardInputs.Orthogonal

namespace TargetReconstruction.Flux.MeanOdd
open Paper SectorIdentity
open scoped SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V} {k : ℕ}

abbrev p (s : Finset (ℕ × ℕ)) := s.sup (schwartzSeminormFamily ℂ Space ℂ)

/-- Conjugating a test cannot increase the chosen Schwartz seminorm. -/
theorem conjugate_le (s : Finset (ℕ × ℕ)) (f : Test) : p s (conjugateTest f) ≤ p s f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  rintro ⟨k,n⟩ hi
  refine le_trans ?_ (Seminorm.le_finset_sup_apply (x := f) hi)
  apply SchwartzMap.seminorm_le_bound ℂ k n _ (apply_nonneg _ _)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Complex.conjLIE ∘ f) x‖ ≤ _
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact SchwartzMap.le_seminorm ℂ k n f x

/-- The adjoint word reverses the order and conjugates every letter. -/
theorem dagger_map (o : Ops V) (v : Fin k → V) (f : Fin k → Test) (l : List (Fin k)) :
    dagger o (l.map fun i => (v i, f i)) =
      l.reverse.map fun i => (o.star (v i), conjugateTest (f i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, dagger, ih, List.reverse_cons, List.map_append,
      List.map_nil]

omit [AddCommGroup V] [Module ℂ V] in
/-- The bound for a single field can use a nonnegative constant and any larger family of seminorms. -/
theorem fields (R : Regular T) :
    ∃ E : Module.End ℂ T.domain, ∀ v n, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)) (m : ℕ),
      0 ≤ C ∧ ∀ t, s ⊆ t → ∀ f ψ,
        ‖(E^n) (T.field v f ψ)‖ ≤ C * p t f * ‖(E^m) ψ‖ := by
  obtain ⟨E,_,h,_⟩ := R.bounds
  refine ⟨E, fun v n => ?_⟩
  obtain ⟨N,hv⟩ := h v
  obtain ⟨C,s,hc⟩ := hv n
  refine ⟨|C|,s,n+N,abs_nonneg _,fun t ht f ψ => (hc f ψ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self C) ((show p s ≤ p t from Finset.sup_mono ht) f) (apply_nonneg _ _) (abs_nonneg _))
    (norm_nonneg _)

/-- Iterating the energy estimates along a list of indices controls both orders of the word. -/
theorem list_bound (W : Wightman o T) (R : Regular T) (v : Fin k → V) (l : List (Fin k)) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ t, s ⊆ t → ∀ (f : Fin k → Test),
      ‖T.word (l.map fun i => (v i, f i)) (vac W)‖ ≤ C * (l.map fun i => p t (f i)).prod := by
  obtain ⟨E,h⟩ := fields R
  suffices ∀ n : ℕ, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ t, s ⊆ t →
      ∀ (f : Fin k → Test), ‖(E^n) (T.word (l.map fun i => (v i, f i)) (vac W))‖ ≤
        C * (l.map fun i => p t (f i)).prod by
    simpa only [pow_zero, Module.End.one_apply] using this 0
  induction l with
  | nil =>
    intro n
    refine ⟨‖(E^n) (vac W)‖, ∅, norm_nonneg _, fun _ _ _ => ?_⟩
    simp [Theory.word]
  | cons i l ih =>
    intro n
    obtain ⟨C,s,m,hC,hc⟩ := h (v i) n
    obtain ⟨D,r,hD,hd⟩ := ih m
    refine ⟨C*D,s ∪ r,mul_nonneg hC hD,fun t ht f => ?_⟩
    obtain ⟨hs,hr⟩ := Finset.union_subset_iff.mp ht
    let ψ := T.word (l.map fun j => (v j, f j)) (vac W)
    refine (hc t hs (f i) ψ).trans ?_
    refine (mul_le_mul_of_nonneg_left (hd t hr f) (mul_nonneg hC (apply_nonneg _ _))).trans ?_
    rw [List.map_cons, List.prod_cons]
    exact le_of_eq (by ring)

/-- Translating every letter translates the resulting vector. -/
theorem translated (W : Wightman o T) (l : List (Fin k)) (v : Fin k → V) (f : Fin k → Test)
    (a : Space) :
    T.poincare a 1 (T.word (l.map fun i => (v i, f i)) (vac W)) =
      T.word (l.map fun i => (v i, (f i).compSubConstCLM ℂ a)) (vac W) := by
  induction l with
  | nil => exact W.vacuum_invariant _ _
  | cons i l ih => exact Ward.Orthogonal.translate_field W a (v i) (f i) ih

/-- Translation does not change the norm of the word vector. -/
theorem norm_translate (W : Wightman o T) (l : List (Fin k)) (v : Fin k → V)
    (f : Fin k → Test) (a : Space) :
    ‖T.word (l.map fun i => (v i, (f i).compSubConstCLM ℂ a)) (vac W)‖ =
      ‖T.word (l.map fun i => (v i, f i)) (vac W)‖ := by
  simpa only [Submodule.norm_coe, LinearIsometryEquiv.norm_map] using
    congrArg norm (translated W l v f a).symm

/-- One constant and one family of seminorms suffice for all translates and their adjoints. -/
theorem uniform (W : Wightman o T) (R : Regular T) (v : Fin k → V) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (f : Fin k → Test) (a : Space),
      ‖T.word (moved v f a) (vac W)‖ ≤ C * ∏ i, p s (f i) ∧
      ‖T.word (dagger o (moved v f a)) (vac W)‖ ≤ C * ∏ i, p s (f i) := by
  let l := List.ofFn (id : Fin k → Fin k)
  let u := fun i => o.star (v i)
  obtain ⟨C,s,_,hc⟩ := list_bound W R v l
  obtain ⟨D,r,hD,hd⟩ := list_bound W R u l.reverse
  let t := s ∪ r
  refine ⟨max C D,t,fun f a => ?_⟩
  have hp : 0 ≤ ∏ i, p t (f i) := Finset.prod_nonneg fun _ _ => apply_nonneg _ _
  have eq : moved v f a = l.map fun i => (v i,(f i).compSubConstCLM ℂ a) := by
    simp [moved,l,List.map_ofFn]
  rw [eq, dagger_map, norm_translate]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C D) hp)
    simpa [l,List.map_ofFn,List.prod_ofFn] using hc t Finset.subset_union_left f
  · let g := fun i => conjugateTest (f i)
    change ‖T.word (l.reverse.map fun i => (u i,(g i).compSubConstCLM ℂ a)) (vac W)‖ ≤ _
    rw [norm_translate]
    refine (hd t Finset.subset_union_right g).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C D) hp)
    apply mul_le_mul_of_nonneg_left _ hD
    rw [List.map_reverse, List.prod_reverse]
    simp only [l,List.map_ofFn,Function.comp_def,id_eq,List.prod_ofFn]
    exact Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun _ _ => conjugate_le _ _

end
end TargetReconstruction.Flux.MeanOdd
