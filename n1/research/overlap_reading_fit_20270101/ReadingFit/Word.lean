import ReadingFit.Slot

/-! Tensoring any number of ordered spinor tests. Full slot transformations are applied one coordinate at a time, before evaluating the array. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

abbrev Word := List Atom
abbrev ArrayRow := Word → ℂ

def weight : Word → ℕ
  | [] => 0
  | p :: l => 3 + 2 * degree p + weight l

def fixFirst (p : Atom) : ArrayRow →ₗ[ℂ] ArrayRow :=
  LinearMap.pi fun l => LinearMap.proj (p::l)

def multiline (P : Symbol) : Word → (ArrayRow →ₗ[ℂ] ℂ)
  | [] => LinearMap.proj []
  | p::l => ((LinearMap.proj p).comp (slot P)).comp
      (LinearMap.pi fun q => (multiline P l).comp (fixFirst q))

def tensor (P : Symbol) : Module.End ℂ ArrayRow := LinearMap.pi (multiline P)

theorem empty_test (P : Symbol) (x : ArrayRow) : tensor P x [] = x [] := rfl

theorem test_cons (P : Symbol) (x : ArrayRow) (p : Atom) (l : Word) :
    tensor P x (p::l) = slot P (fun q => tensor P (fixFirst q x) l) p := rfl

theorem weighted (l : Word) :
    weight l = 3*l.length + 2*(l.map degree).sum := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    simp only [weight,List.length_cons,List.map_cons,List.sum_cons,ih]
    omega

end ReadingFit

#print axioms ReadingFit.empty_test
#print axioms ReadingFit.test_cons
#print axioms ReadingFit.weighted
