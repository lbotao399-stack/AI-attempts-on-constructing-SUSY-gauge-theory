import LevelFlow.Seven

/-! Transport preserves combined order in both directions. The action is the same spin action at the two ends. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {Q : ∀ n, Module.End ℂ (V n)}
variable {ι : Type} [Fintype ι] {d : ℕ}

def Aligned (R : List (Layer V d)) (Q : ∀ n, Module.End ℂ (V n)) :=
  ∀ S ∈ R, Layer.aligned S Q

theorem Aligned.adjoin {S : Layer V d} {R : List (Layer V d)}
    (a : S.aligned Q) (g : Aligned R Q) : Aligned (S :: R) Q := by
  intro U e
  rcases List.mem_cons.mp e with rfl|k
  · exact a
  · exact g _ k

theorem Aligned.travel {R : List (Layer V d)} (g : Aligned R Q) (x : Rows V ι d) :
    path ι R (action Q ι d x) = action Q ι d (path ι R x) := by
  induction R with
  | nil => rfl
  | cons S R ih =>
    rw [path_cons,path_cons,ih (fun U e => g U (List.mem_cons_of_mem S e)),
      (g S List.mem_cons_self).step]

theorem Aligned.up {R : List (Layer V d)} (g : Aligned R Q) (x : Rows V ι d) :
    flowing R ι (action Q ι d x) = action Q ι d (flowing R ι x) := by
  rw [seven,seven,map_smul]
  congr 1
  apply (path ι R).injective
  rw [g.travel,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem Aligned.back {R : List (Layer V d)} (g : Aligned R Q) (x : Rows V ι d) :
    returnTo R ι (action Q ι d x) = action Q ι d (returnTo R ι x) := by
  rw [return_eq,return_eq,map_smul,g.travel]

theorem Supported.scale {n : ℕ} {x : Rows V ι d} (e : Supported n x) (a₀ : ℂ) :
    Supported n (a₀ • x) := by
  intro i a
  rw [Pi.smul_apply,e i a,smul_zero]

theorem Supported.back {n : ℕ} {x : Rows V ι d} (e : Supported n x) (R : List (Layer V d)) :
    Supported n (returnTo R ι x) :=
  ((path_supported R x).mpr e).scale _

theorem Supported.up {n : ℕ} {x : Rows V ι d} (e : Supported n x) (R : List (Layer V d)) :
    Supported n (flowing R ι x) :=
  ((inv_supported R x).mpr e).scale _

end LevelFlow

#print axioms LevelFlow.Aligned.adjoin
#print axioms LevelFlow.Aligned.travel
#print axioms LevelFlow.Aligned.up
#print axioms LevelFlow.Aligned.back
#print axioms LevelFlow.Supported.scale
#print axioms LevelFlow.Supported.back
#print axioms LevelFlow.Supported.up
