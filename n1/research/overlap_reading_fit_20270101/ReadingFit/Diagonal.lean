import ReadingFit.Coincide
import ReadingFit.Separation

/-! Columns (4). The incoming average is B. The subtracted lower terms and the remaining diagonal block are computed from it. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable {D : Family V X}

def Tests.lower (D : Family V X) (d : ℕ) (B : V d →ₗ[ℂ] Responses X) :=
  (fit T.read D false d).comp B

def Tests.leftover (D : Family V X) (d : ℕ) (B : V d →ₗ[ℂ] Responses X) :=
  (remove T.read D false d).comp B

def Tests.diagonal (D : Family V X) (d : ℕ) (B : V d →ₗ[ℂ] Responses X) :
    Module.End ℂ (V d) :=
  (T.read d).comp ((LinearMap.proj 0).comp (T.leftover D d B))

variable {B : V d →ₗ[ℂ] Responses X}

theorem Tests.split (D : Family V X) (B : V d →ₗ[ℂ] Responses X) (v : V d) :
    B v = spanMap D false d (T.lower D d B v) + T.leftover D d B v :=
  (add_sub_cancel _ _).symm

theorem Tests.lower_turn (h : OnMenu T.read D false d) (g : T.allowed D false d)
    (r : ∀ v, T.act (B v) = B (T.spin d v)) (v : V d) :
    T.lower D d B (T.spin d v) = T.charge false d (T.lower D d B v) := by
  rw [Tests.lower,LinearMap.comp_apply,LinearMap.comp_apply,← r]
  exact T.coefficients h g _

theorem Tests.leftover_turn (h : OnMenu T.read D false d) (g : T.allowed D false d)
    (r : ∀ v, T.act (B v) = B (T.spin d v)) (v : V d) :
    T.leftover D d B (T.spin d v) = T.act (T.leftover D d B v) := by
  rw [Tests.leftover,LinearMap.comp_apply,LinearMap.comp_apply,← r]
  exact T.remainder h g _

theorem Tests.diagonal_turn (hd : 0 < d) (h : OnMenu T.read D false d) (g : T.allowed D false d)
    (r : ∀ v, T.act (B v) = B (T.spin d v)) (v : V d) :
    T.diagonal D d B (T.spin d v) = T.spin d (T.diagonal D d B v) := by
  change T.read d (T.leftover D d B (T.spin d v) 0) = _
  rw [T.leftover_turn h g r,T.act_at]
  exact T.leading (x := T.leftover D d B v) (h.zero _) hd

end ReadingFit

#print axioms ReadingFit.Tests.split
#print axioms ReadingFit.Tests.lower_turn
#print axioms ReadingFit.Tests.leftover_turn
#print axioms ReadingFit.Tests.diagonal_turn
