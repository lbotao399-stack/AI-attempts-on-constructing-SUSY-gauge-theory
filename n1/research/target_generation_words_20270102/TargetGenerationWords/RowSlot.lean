import TargetGenerationWords.Rows

/-! Locality, linearity and moving one derivative in an outside position. The inserted word can vary freely throughout the region. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open TargetBareDifferences (diffTest moves)
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {d : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V}
variable {p s : Word V} {x : V} {f : Test} {K : Submodule ℂ (Word V → ℂ)}
open scoped Classical
omit [AddCommGroup V] [Module ℂ V] in
theorem reduce_support {e a : V × Test} (h : safe U (p ++ e :: s))
    (b : tsupport a.2 ⊆ tsupport e.2) : safe U (p ++ a :: s) := by
  have g := Lower.Passage.smaller h.2 b
  refine ⟨⟨g.1,?_⟩,g⟩
  have k := h.1.2
  simp only [List.forall_mem_append,List.forall_mem_cons] at k ⊢
  exact ⟨k.1,fun x hx => k.2.1 x (b hx),k.2.2⟩

theorem prefix_slot (b : safe U (p ++ (x,f) :: s)) {u : Word V} (i : located U u) :
    Disjoined (u ++ p ++ (x,f) :: s) := by
  rw [List.append_assoc]
  exact separate_inside b.2 i

theorem row_linear (a : Words.SmearedLaws W) (b : safe U (p ++ (x,f) :: s))
    (z : ℂ) (v v' : V) :
    row W U (p ++ (z • v + v',f) :: s) =
      z • row W U (p ++ (v,f) :: s) + row W U (p ++ (v',f) :: s) := by
  funext u
  by_cases c : located U u
  · have g := a.linear_label (u ++ p) s z v v' f (by_tests (prefix_slot b c) (by simp))
    simpa only [same_row c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,List.append_assoc] using g
  · simp [row,c]

theorem row_move (a : moves W d) (b : safe U (p ++ (x,f) :: s)) (μ : Fin 4) (v : V) :
    row W U (p ++ (d μ v,f) :: s) = -row W U (p ++ (v,diffTest μ f) :: s) := by
  funext u
  by_cases c : located U u
  · simpa only [same_row c,Pi.neg_apply,List.append_assoc] using
      a (u ++ p) s f x (prefix_slot b c) μ v
  · simp [row,c]

theorem row_null (b : safe U (p ++ (x,f) :: s)) (g : NullOn W ⊤ x) :
    row W U (p ++ (x,f) :: s) = 0 := by
  funext u
  by_cases c : located U u
  · simpa only [same_row c,Pi.zero_apply,List.append_assoc] using
      g (u ++ p) s f (fun _ _ => Submodule.mem_top) (prefix_slot b c)
  · simp [row,c]

end
end TargetGenerationWords

#print axioms TargetGenerationWords.reduce_support
#print axioms TargetGenerationWords.prefix_slot
#print axioms TargetGenerationWords.row_linear
#print axioms TargetGenerationWords.row_move
#print axioms TargetGenerationWords.row_null
