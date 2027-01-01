import LevelFlow.Positions

/-! The exact conversion from divided powers on the diagonal to divided powers at individual positions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {ι : Type} [Fintype ι]

def multiFac (b : Multi) : ℂ := ∏ μ, (Nat.factorial (b μ) : ℂ)

def positionFac (α : Powers ι) : ℂ := ∏ j, multiFac (α j)

def count (α : Powers ι) : ℂ := multiFac (diag α) / positionFac α

theorem multi_ne (b : Multi) : multiFac b ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro μ _
  exact_mod_cast Nat.factorial_ne_zero (b μ)

theorem position_ne (α : Powers ι) : positionFac α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => multi_ne _)

theorem count_ne (α : Powers ι) : count α ≠ 0 := div_ne_zero (multi_ne _) (position_ne _)

theorem count_zero : count (0 : Powers ι) = 1 := by
  simp [count,diag,positionFac,multiFac]

theorem single (α : Powers Unit) : count α = 1 := by
  simp [count,diag,positionFac,div_self (multi_ne (α ()))]

def mon (x : Fin 4 → ℂ) (b : Multi) := ∏ μ, (x μ) ^ b μ

theorem restrict (x : Fin 4 → ℂ) (α : Powers ι) :
    (∏ i, mon x (α i) / multiFac (α i)) =
      count α * (mon x (diag α) / multiFac (diag α)) := by
  have e : (∏ i, mon x (α i)) = mon x (diag α) := by
    unfold mon
    rw [Finset.prod_comm]
    simp_rw [on_axis,Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_div_distrib,e,count,div_mul_div_comm, mul_comm (positionFac α),
    mul_div_mul_left _ _ (multi_ne _)]
  rfl

end LevelFlow

#print axioms LevelFlow.multi_ne
#print axioms LevelFlow.position_ne
#print axioms LevelFlow.count_ne
#print axioms LevelFlow.count_zero
#print axioms LevelFlow.single
#print axioms LevelFlow.restrict
