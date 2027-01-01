import ReadingFit.Blocks

/-! The fitting map on profiles. Matching the readings determines all coefficients uniquely, both for the reduced set and for the full set. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}

def fit (P : ∀ n, X →ₗ[ℂ] V n) (D : Family V X) (b : Bool) (d : ℕ) :
    Responses X →ₗ[ℂ] Inputs V b d :=
  (solve rank (matrix P D b d)).comp (readings P b d)

def remove (P : ∀ n, X →ₗ[ℂ] V n) (D : Family V X) (b : Bool) (d : ℕ) :
    Module.End ℂ (Responses X) :=
  LinearMap.id - (spanMap D b d).comp (fit P D b d)

variable {P : ∀ n, X →ₗ[ℂ] V n} {D : Family V X}

theorem OnMenu.matching (h : OnMenu P D b d) (x : Responses X) :
    readings P b d (spanMap D b d (fit P D b d x)) = readings P b d x :=
  h.system.solved (readings P b d x)

theorem OnMenu.unique (h : OnMenu P D b d) {x : Responses X} {z : Inputs V b d} :
    readings P b d (spanMap D b d z) = readings P b d x ↔ z = fit P D b d x :=
  ⟨fun e => h.system.inj (e.trans (h.matching x).symm),fun e => e.symm ▸ h.matching x⟩

theorem OnMenu.zero (h : OnMenu P D b d) (x : Responses X) :
    readings P b d (remove P D b d x) = 0 := by
  change readings P b d (x - spanMap D b d (fit P D b d x)) = 0
  rw [map_sub,h.matching,sub_self]

theorem OnMenu.recover (h : OnMenu P D b d) (z : Inputs V b d) :
    fit P D b d (spanMap D b d z) = z := h.system.back z

theorem OnMenu.stable (h : OnMenu P D b d) (x : Responses X) :
    remove P D b d (remove P D b d x) = remove P D b d x := by
  have k : fit P D b d (remove P D b d x) = 0 := by
    rw [fit,LinearMap.comp_apply,h.zero,map_zero]
  exact sub_eq_self.mpr ((congrArg (spanMap D b d) k).trans (map_zero _))

end ReadingFit

#print axioms ReadingFit.OnMenu.matching
#print axioms ReadingFit.OnMenu.unique
#print axioms ReadingFit.OnMenu.zero
#print axioms ReadingFit.OnMenu.recover
#print axioms ReadingFit.OnMenu.stable
