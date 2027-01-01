import ReadingFit.Omission
import ReadingFit.Turn

/-! Removing degree zero breaks stability, even if every strictly positive degree is kept. The error does not go to zero with increasing width. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open LatticeCharacter (spinPhase)

def twist (x : Atom → ℂ) (p : Atom) := spinPhase p.2.1 * x p

variable (K : Kernel) (M : ℕ) [NeZero M]

theorem seed_pos (j : Spin) (a : Fin 3) (p : Atom) (h : 0 < degree p) :
    slot (table K M) (seed K M j a) p = 0 := by
  rw [seed_read,delta,if_neg]
  rintro rfl
  simp [degree,mass_zero] at h

theorem seed_query (c : Fin 3) :
    seed K M 0 c (query c) = (cost K M : ℂ) := by
  have h := seed_pos K M 0 c (query c) (by simp [query,degree,first_order])
  rw [read_one _ _ _ _ 1 (by intro i; simp [seed_constant]),mul_one] at h
  exact sub_eq_zero.mp h

theorem seed_after (c : Fin 3) :
    slot (table K M) (twist (seed K M 0 c)) (query c) = -2 * Complex.I * cost K M := by
  rw [read_one _ _ _ _ Complex.I]
  · rw [twist,seed_query]
    change -Complex.I * (cost K M:ℂ) - _ = _
    ring
  · intro i
    rw [twist,seed_constant]
    by_cases e : i = 0 <;> simp [e,spinPhase]

theorem seed_error (c : Fin 3) :
    1/2 < ‖slot (table K M) (twist (seed K M 0 c)) (query c)‖ := by
  rw [seed_after,norm_mul,norm_mul,norm_neg,Complex.norm_I,show ‖(2:ℂ)‖ = 2 by norm_num,
    Complex.norm_real,Real.norm_of_nonneg (cost_pos K M).le]
  linarith [cost_floor K M]

end ReadingFit

#print axioms ReadingFit.seed_pos
#print axioms ReadingFit.seed_query
#print axioms ReadingFit.seed_after
#print axioms ReadingFit.seed_error
