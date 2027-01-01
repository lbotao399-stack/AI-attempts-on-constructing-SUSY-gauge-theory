import VisibleFlow.Detect

/-! Scalar test on a specified row of the step. The other entries do not have to be computed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}
open LevelFlow

def Discrepancy (T : Tests X V) (B : Family V X) (Q : ∀ n, Module.End ℂ (V n))
    (ι : Type) [Fintype ι] (p : 0 < t) (u : t ≤ d) (z : ℂ) (f : V t →ₗ[ℂ] ℂ) : Prop :=
    ∃ x : Rows V ι d,
      (f (step T B z ι d (action Q ι d x) (spot ι p u)) -
        f (action Q ι d (step T B z ι d x) (spot ι p u)) = 2) ∧
      step T B z ι d (action Q ι d x) ≠ action Q ι d (step T B z ι d x)

def mismatch {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (A G : Module.End ℂ Y) (v : Y) (f : Y →ₗ[ℂ] ℂ) := f (A (G v)) - f (G (A v)) = 2

theorem observe (Q : ∀ n, Module.End ℂ (V n)) (ι : Type) [Fintype ι]
    (p : 0 < t) (u : t ≤ d) (z : ℂ) (v : V t) (f : V t →ₗ[ℂ] ℂ)
    (e : mismatch (mainBlock T B t) (Q t) v f) :
    Discrepancy T B Q ι p u z f := by
  obtain ⟨x,r⟩ := detect (T := T) (B := B) Q ι p u z v
  unfold mismatch at e
  have a := congrArg f r
  rw [map_sub,map_sub,e] at a
  refine ⟨x,a,fun k => ?_⟩
  rw [k,sub_self] at a
  norm_num at a

end VisibleFlow

#print axioms VisibleFlow.observe
