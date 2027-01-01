import LevelFlow.Path

/-! Ordered inverses of Columns (7) including the volume factor. An empty list is an identity at either end. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {Q : ∀ n, Module.End ℂ (V n)}
variable {ι : Type} [Fintype ι] {d : ℕ}

def stretch (R : List (Layer V d)) : ℂ := (R.map Layer.spacing).prod

theorem stretch_ne (R : List (Layer V d)) : stretch R ≠ 0 := by
  induction R with
  | nil => exact one_ne_zero
  | cons S R ih => exact mul_ne_zero S.spacing_ne ih

def flowing (R : List (Layer V d)) (ι : Type) [Fintype ι] :
    Module.End ℂ (Rows V ι d) :=
  (stretch R ^ 4)⁻¹ • (path ι R).symm.toLinearMap

def returnTo (R : List (Layer V d)) (ι : Type) [Fintype ι] :
    Module.End ℂ (Rows V ι d) :=
  stretch R ^ 4 • (path ι R).toLinearMap

theorem seven (R : List (Layer V d)) (x : Rows V ι d) :
    flowing R ι x = (stretch R ^ 4)⁻¹ • (path ι R).symm x := rfl

theorem return_eq (R : List (Layer V d)) (x : Rows V ι d) :
    returnTo R ι x = stretch R ^ 4 • path ι R x := rfl

theorem empty (x : Rows V ι d) :
    flowing [] ι x = x ∧ returnTo [] ι x = x := by
  simp [seven,return_eq,stretch,path]

theorem cut (R W : List (Layer V d)) (x : Rows V ι d) :
    flowing (R ++ W) ι x = flowing W ι (flowing R ι x) := by
  have e : stretch (R ++ W) = stretch R * stretch W := by
    simp [stretch]
  rw [seven,e,mul_pow,mul_inv_rev,inv_append,seven,seven,map_smul,smul_smul]

theorem recover (R : List (Layer V d)) (x : Rows V ι d) :
    returnTo R ι (flowing R ι x) = x := by
  rw [return_eq,seven,map_smul,LinearEquiv.apply_symm_apply,
    smul_inv_smul₀ (pow_ne_zero _ (stretch_ne _))]

theorem recover' (R : List (Layer V d)) (x : Rows V ι d) :
    flowing R ι (returnTo R ι x) = x := by
  rw [seven,return_eq,map_smul,LinearEquiv.symm_apply_apply,
    inv_smul_smul₀ (pow_ne_zero _ (stretch_ne _))]

end LevelFlow

#print axioms LevelFlow.stretch_ne
#print axioms LevelFlow.seven
#print axioms LevelFlow.return_eq
#print axioms LevelFlow.empty
#print axioms LevelFlow.cut
#print axioms LevelFlow.recover
#print axioms LevelFlow.recover'
