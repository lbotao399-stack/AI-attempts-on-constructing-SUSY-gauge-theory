import LevelFlow.Level

/-! Lists are written in order of increasing resolution. Descending applies the last entry first. Taking the inverse reverses this order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {Q : ∀ n, Module.End ℂ (V n)}
variable {ι : Type} [Fintype ι] {d : ℕ}

def path (ι : Type) [Fintype ι] :
    List (Layer V d) → Rows V ι d ≃ₗ[ℂ] Rows V ι d
  | [] => LinearEquiv.refl _ _
  | S :: R => (path ι R).trans (S.matrix ι)

theorem path_cons (S : Layer V d) (R : List (Layer V d)) (x : Rows V ι d) :
    path ι (S :: R) x = S.matrix ι (path ι R x) := rfl

theorem inv_cons (S : Layer V d) (R : List (Layer V d)) (x : Rows V ι d) :
    (path ι (S :: R)).symm x = (path ι R).symm ((S.matrix ι).symm x) := rfl

theorem path_append (R W : List (Layer V d)) (x : Rows V ι d) :
    path ι (R ++ W) x = path ι R (path ι W x) := by
  induction R with
  | nil => rfl
  | cons S R ih => rw [List.cons_append,path_cons,path_cons,ih]

theorem inv_append (R W : List (Layer V d)) (x : Rows V ι d) :
    (path ι (R ++ W)).symm x = (path ι W).symm ((path ι R).symm x) := by
  apply (path ι (R ++ W)).injective
  rw [LinearEquiv.apply_symm_apply,path_append,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem path_supported (R : List (Layer V d)) {n : ℕ} (x : Rows V ι d) :
    Supported n (path ι R x) ↔ Supported n x := by
  induction R with
  | nil => rfl
  | cons S R ih => rw [path_cons,S.filtration,ih]

theorem inv_supported (R : List (Layer V d)) {n : ℕ} (x : Rows V ι d) :
    Supported n ((path ι R).symm x) ↔ Supported n x := by
  rw [← path_supported R,LinearEquiv.apply_symm_apply]

end LevelFlow

#print axioms LevelFlow.path_cons
#print axioms LevelFlow.inv_cons
#print axioms LevelFlow.path_append
#print axioms LevelFlow.inv_append
#print axioms LevelFlow.path_supported
#print axioms LevelFlow.inv_supported
