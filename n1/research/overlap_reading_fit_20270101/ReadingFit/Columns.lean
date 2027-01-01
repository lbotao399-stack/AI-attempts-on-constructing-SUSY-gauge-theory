import ReadingFit.Leading

/-! A commutation test on the original columns implies commutation on their whole span. No hypothesis refers to the inverse fitting matrix. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable {D : Family V X}

def Tests.intertwines (D : Family V X) (n : ℕ) :=
  ∀ v, T.act (D n v) = D n (T.spin n v)
def Tests.allowed (D : Family V X) (b : Bool) (d : ℕ) :=
  ∀ i : Menu b d, T.intertwines D (level i)

theorem Tests.act_at (x : Responses X) (α : Multi) : T.act x α = T.turn (x α) := rfl

theorem Tests.shift (γ : Multi) (x : Responses X) :
    T.act (ReadingFit.shift γ x) = ReadingFit.shift γ (T.act x) := by
  funext α
  rw [T.act_at,shift_at,shift_at]
  split
  · rfl
  · exact map_zero _

theorem Tests.on_span (v : T.allowed D b d) (z : Inputs V b d) :
    T.act (spanMap D b d z) = spanMap D b d (T.charge b d z) := by
  simp only [spanMap,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [insert,LinearMap.comp_apply,T.shift,v i (z i)]
  rfl

theorem Tests.coefficients (h : OnMenu T.read D b d) (v : T.allowed D b d)
    (x : Responses X) : fit T.read D b d (T.act x) = T.charge b d (fit T.read D b d x) := by
  symm
  apply h.unique.mp
  have a := T.rotate (h.zero x)
  change readings T.read b d (T.act (x - spanMap D b d (fit T.read D b d x))) = 0 at a
  rw [map_sub,T.on_span v,map_sub,sub_eq_zero] at a
  exact a.symm

theorem Tests.remainder (h : OnMenu T.read D b d) (v : T.allowed D b d)
    (x : Responses X) : remove T.read D b d (T.act x) = T.act (remove T.read D b d x) := by
  simp only [remove,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    map_sub,T.on_span v,T.coefficients h v]

end ReadingFit

#print axioms ReadingFit.Tests.act_at
#print axioms ReadingFit.Tests.shift
#print axioms ReadingFit.Tests.on_span
#print axioms ReadingFit.Tests.coefficients
#print axioms ReadingFit.Tests.remainder
