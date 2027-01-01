import LevelFlow.One

/-! Short distance (4) on the exact ordered coordinates. This is the change to a fixed reference scale, including its fourth power. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {Q : ∀ n, Module.End ℂ (V n)}
variable {ι : Type} [Fintype ι] {d : ℕ}

def atReference (R : List (Layer V d)) (a : ℂ) (ι : Type) [Fintype ι] :
    Module.End ℂ (Rows V ι d) :=
  (a ^ 4)⁻¹ • returnTo R ι

theorem conversion (R : List (Layer V d)) (a : ℂ) (x : Rows V ι d) :
    atReference R a ι x = (a ^ 4)⁻¹ • returnTo R ι x := rfl

theorem true_scale (R : List (Layer V d)) {a t : ℂ} (e : a = stretch R * t)
    (x : Rows V ι d) :
    atReference R a ι x = (t ^ 4)⁻¹ • path ι R x := by
  rw [conversion,return_eq,e,mul_pow,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (stretch_ne R)),mul_one]

theorem same_start (R W : List (Layer V d)) {a : ℂ} (p : a ≠ 0)
    (x : Rows V ι d) :
    a ^ 4 • flowing (R ++ W) ι (atReference R a ι x) = flowing W ι x := by
  rw [cut,conversion,map_smul,map_smul,recover',
    smul_inv_smul₀ (pow_ne_zero _ p)]

theorem same_start_iff (R W : List (Layer V d)) {a : ℂ} (p : a ≠ 0)
    (x y : Rows V ι d) :
    a ^ 4 • flowing (R ++ W) ι y = flowing W ι x ↔ y = atReference R a ι x := by
  rw [← same_start R W p x]
  exact (show Injective (fun t : Rows V ι d => a ^ 4 • flowing (R ++ W) ι t) from
    (smul_right_injective _ (pow_ne_zero _ p)).comp
      (show LeftInverse (returnTo (R ++ W) ι) (flowing (R ++ W) ι) from recover _).injective).eq_iff

theorem Aligned.reference {R : List (Layer V d)} (g : Aligned R Q) (a : ℂ)
    (x : Rows V ι d) :
    atReference R a ι (action Q ι d x) = action Q ι d (atReference R a ι x) := by
  rw [conversion,conversion,g.back,map_smul]

theorem Supported.reference {n : ℕ} {x : Rows V ι d} (e : Supported n x)
    (R : List (Layer V d)) (a : ℂ) : Supported n (atReference R a ι x) :=
  (e.back R).scale _

end LevelFlow

#print axioms LevelFlow.conversion
#print axioms LevelFlow.true_scale
#print axioms LevelFlow.same_start
#print axioms LevelFlow.same_start_iff
#print axioms LevelFlow.Aligned.reference
#print axioms LevelFlow.Supported.reference
