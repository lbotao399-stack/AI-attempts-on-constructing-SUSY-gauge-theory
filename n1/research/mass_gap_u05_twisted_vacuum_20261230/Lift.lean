import TwistedVacuum.TwoCopies

/-! Lift the two boundary values into a single positive quadratic form. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {X Z : Type} {K : Z → Z → ℝ} {τ : Z → Z}


def choose (τ : Z → Z) (x : X → Z) (a : Bool × X) :=
  if a.1 then τ (x a.2) else x a.2

theorem lifted_cut (h : Reflection K τ) (x : X → Z) (f : X → ℝ) (a b : Bool × X) :
    doubled (cut K x f) (exit K τ x f) a b =
      f a.2 * f b.2 * K (choose τ x a) (choose τ x b) := by
  rcases a with ⟨p,u⟩
  rcases b with ⟨q,v⟩
  cases p <;> cases q <;> simp [doubled,cut,exit,choose,h.isometry,h.adjoint]

theorem shared_cut (h : Reflection K τ)
    (hm : ∀ {ι : Type} [Fintype ι] (b : ι → Z), Multiplier (fun i j => K (b i) (b j)))
    (x : X → Z) (f : X → ℝ) {F G : X → X → ℝ} (ht : Tested (doubled F G)) :
    Tested (doubled (fun a b => cut K x f a b * F a b)
      (fun a b => exit K τ x f a b * G a b)) := by
  have eq : doubled (fun a b => cut K x f a b * F a b)
      (fun a b => exit K τ x f a b * G a b) =
      fun a b => (f a.2 * f b.2 * K (choose τ x a) (choose τ x b)) * doubled F G a b := by
    funext a b
    rw [← lifted_cut h]
    unfold doubled
    split <;> rfl
  rw [eq]
  constructor
  · intro a b
    rw [mul_comm (f a.2),h.symm (choose τ x a),ht.swap]
  · intro ι _ c
    exact ((rankOne (fun i => f (c i).2)).mul (hm (choose τ x ∘ c))) _ (ht.pos c)

#print axioms TwistedVacuum.choose
#print axioms TwistedVacuum.lifted_cut
#print axioms TwistedVacuum.shared_cut

end TwistedVacuum
end
