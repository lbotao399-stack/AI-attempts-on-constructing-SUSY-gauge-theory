import LevelFlow.Pivots

/-! The inverse on all position derivatives is an explicit finite sweep. Its construction only needs the computed diagonal pivots. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

variable (T : Tests X V) (B : Family V X) {s : ℕ}
variable {ι : Type} [Fintype ι] {d : ℕ}
variable (h : T.works B s) (a : d ≤ s) {z : ℂ} (u : z ≠ 0)

def forward (h : T.works B s) (a : d ≤ s) (z : ℂ) (ι : Type) [Fintype ι] :
    Module.End ℂ (Rows V ι d) :=
  (solve priority ((undo T B h a z ι).comp (step T B z ι d))).comp (undo T B h a z ι)

include u in
theorem backward_forward (x : Rows V ι d) :
    step T B z ι d (forward T B h a z ι x) = x :=
  undo_inj T B h a u ((triangular T B h a (ι := ι) u).solved (undo T B h a z ι x))

include u in
theorem forward_backward (x : Rows V ι d) :
    forward T B h a z ι (step T B z ι d x) = x :=
  (triangular T B h a (ι := ι) u).back x

def down (h : T.works B s) (a : d ≤ s) {z : ℂ} (u : z ≠ 0) (ι : Type) [Fintype ι] :
    Rows V ι d ≃ₗ[ℂ] Rows V ι d :=
  { step T B z ι d with
    invFun := forward T B h a z ι
    left_inv := forward_backward T B h a u
    right_inv := backward_forward T B h a u }

include u in
theorem forward_supported {x : Rows V ι d} {n : ℕ} (p : Supported n x) :
    Supported n (forward T B h a z ι x) :=
  reflected T B h a u (by rwa [backward_forward T B h a u])

include u in
theorem forward_turn (g : T.symmetry B s) (x : Rows V ι d) :
    forward T B h a z ι (action T.spin ι d x) = action T.spin ι d (forward T B h a z ι x) := by
  apply (down T B h a u ι).injective
  change step T B z ι d _ = step T B z ι d _
  rw [turn T B h g a,backward_forward T B h a u,backward_forward T B h a u]

end LevelFlow

#print axioms LevelFlow.backward_forward
#print axioms LevelFlow.forward_backward
#print axioms LevelFlow.forward_supported
#print axioms LevelFlow.forward_turn
