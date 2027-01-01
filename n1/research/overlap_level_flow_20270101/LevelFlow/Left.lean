import LevelFlow.Units

/-! Inverse column factors multiply on the left. The remaining inverse has no dependence on the profile ratio. -/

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
variable (b : ℕ → ℂ) (k : ∀ n, 0 < n → n ≤ d → b n ≠ 0)

def baseInv (h : T.works B s) (a : d ≤ s) (b : ℕ → ℂ) (ι : Type) [Fintype ι] :
    Module.End ℂ (Rows V ι d) :=
  (units (fun n => (b n)⁻¹) 1 ι d).comp (forward T B h a 1 ι)

include k in
theorem strip_right (x : Rows V ι d) :
    stripped T B b ι d (baseInv T B h a b ι x) = x := by
  rw [← restore T B b (one_ne_zero),inv_one,baseInv,LinearMap.comp_apply]
  have t := cancel b k (z := 1) one_ne_zero (forward T B h a 1 ι x)
  rw [inv_one] at t
  rw [t,backward_forward T B h a one_ne_zero]

include k in
theorem strip_left (x : Rows V ι d) :
    baseInv T B h a b ι (stripped T B b ι d x) = x := by
  rw [baseInv,stripped,LinearMap.comp_apply,LinearMap.comp_apply,
    forward_backward T B h a one_ne_zero]
  funext i
  rw [units_at,units_at,one_pow,mul_one,mul_one,
    inv_smul_smul₀ (k _ (pos i) (small i))]

include u k in
theorem left_factor (x : Rows V ι d) :
    forward T B h a z ι x = units b z⁻¹ ι d (baseInv T B h a b ι x) := by
  apply (down T B h a u ι).injective
  change step T B z ι d _ = step T B z ι d _
  rw [backward_forward T B h a u,restore T B b u,strip_right T B h a b k]

end LevelFlow

#print axioms LevelFlow.strip_right
#print axioms LevelFlow.strip_left
#print axioms LevelFlow.left_factor
