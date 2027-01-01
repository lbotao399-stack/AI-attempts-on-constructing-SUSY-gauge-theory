import ReadingFit.Colour

/-! The alternating pair passes every positive total order and fails after one turn at every width and every colour. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open LatticeCharacter (spinPhase)
def mate (c : Fin 3) : Atom := (0,1,c)

variable (K : Kernel) (M : ℕ) [NeZero M]

theorem even_pos (p q : Atom) (e : 0 < degree p + degree q) :
    tensor (table K M) (pairSeeds K M) [p,q] = 0 := by
  rw [pairSeeds,map_sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [pair_test,alternating]
  by_cases hp : 0 < degree p
  · rw [seed_pos K M _ _ p hp,seed_pos K M _ _ p hp]; ring
  · have hq : 0 < degree q := by omega
    rw [seed_pos K M _ _ q hq,seed_pos K M _ _ q hq]; ring

theorem even_zero (c : Fin 3) :
    tensor (table K M) (pairSeeds K M) [source c,mate c] = 1 := by
  rw [pairSeeds,map_sum,Finset.sum_apply]
  simp only [pair_test,alternating,seed_read]
  simp [source,mate,delta]

theorem even_turn (c : Fin 3) :
    tensor (table K M) (rho (pairSeeds K M)) [query c,mate c] = 2 * cost K M := by
  have b (j : Spin) (a : Fin 3) :
      slot (table K M) (twist (seed K M j a)) (mate c) =
        Complex.I * (if 1=j ∧ c=a then 1 else 0) := by
    rw [mate,bare_constant _ (physical_origin K M),twist,seed_constant]
    rfl
  rw [pairSeeds,map_sum,map_sum,Finset.sum_apply,Finset.sum_eq_single c]
  · rw [alternating_turn,pair_test,alternating,b,b,seed_after]
    simp
    linear_combination -2 * (cost K M : ℂ) * Complex.I_mul_I
  · intro a _ e
    rw [alternating_turn,pair_test,alternating,b,b]
    simp [Ne.symm e]
  · simp

theorem even_error (c : Fin 3) :
    1/2 < ‖tensor (table K M) (rho (pairSeeds K M)) [query c,mate c]‖ := by
  rw [even_turn,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_real,
    Real.norm_of_nonneg (cost_pos K M).le]
  linarith [cost_floor K M]

end ReadingFit

#print axioms ReadingFit.even_pos
#print axioms ReadingFit.even_zero
#print axioms ReadingFit.even_turn
#print axioms ReadingFit.even_error
