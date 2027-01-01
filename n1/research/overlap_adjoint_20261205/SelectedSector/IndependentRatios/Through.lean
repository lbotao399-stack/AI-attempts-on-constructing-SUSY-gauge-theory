import IndependentRatios.Joint

/-! Recover the marginal observable from its pointwise dependence set by a measurable extension by zero. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I] {C : Matrix I I ℝ} {β : ℂ}
  {s t : Finset I} {f h : (I → ℝ) → ℂ}
  (p : C.PosDef) (d : ∀ i ∈ s, ∀ j ∈ t, C i j = 0)

def depends (s : Finset I) (f : (I → ℝ) → ℂ) : Prop :=
  ∀ x y : I → ℝ, (∀ i ∈ s, x i = y i) → f x = f y

omit [Fintype I] [DecidableEq I] in
theorem enlarge (u : depends s f) (v : s ⊆ t) : depends t f :=
  fun x y e => u x y fun i hi => e i (v hi)

omit [Fintype I] in
theorem mul (u : depends s f) (v : depends t h) : depends (s ∪ t) (fun z => f z * h z) :=
  fun x y e => congrArg₂ (· * ·) (u x y fun i hi => e i (Finset.mem_union_left _ hi))
    (v x y fun j hj => e j (Finset.mem_union_right _ hj))

omit [Fintype I] in
theorem through (u : depends s f) (hf : Measurable f) :
    ∃ F : (s → ℝ) → ℂ, Measurable F ∧ f = fun z => F (z ∘ Subtype.val) := by
  let E := fun (z : s → ℝ) (i : I) => if b : i ∈ s then z ⟨i,b⟩ else 0
  have m : Measurable E := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hi : i ∈ s
    · simp only [E,dif_pos hi]
      exact measurable_pi_apply _
    simp only [E,dif_neg hi]
    exact measurable_const
  refine ⟨f ∘ E,hf.comp m,?_⟩
  funext z
  exact u _ _ (fun i hi => by simp [E,hi])

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.depends
#print axioms XuGap.IndependentRatios.enlarge
#print axioms XuGap.IndependentRatios.mul
#print axioms XuGap.IndependentRatios.through
