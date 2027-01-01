import ReadingFit.Finite

/-! The omitted pair has doubled weight six. At weight eight the rotated error is strictly above one half, with arbitrary finitely many higher spinor tests allowed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable (K : Kernel) (M : ℕ) [NeZero M]

theorem transfer_short {x y : ArrayRow} {k : ℕ} (h : Before weight k (x-y))
    {l : Word} (v : weight l < k) :
    tensor (table K M) x l = tensor (table K M) y l := by
  have b := (physical_origin K M).all_slots.maps h l v
  rwa [map_sub,Pi.sub_apply,sub_eq_zero] at b

theorem actual_pass {d : ℕ} (p q : Atom) (u : 0 < degree p + degree q)
    (v : degree p + degree q ≤ d) :
    tensor (table K M) (actualPair K M d) [p,q] = 0 := by
  rw [transfer_short K M (actual_short K M d) (by simp only [weight]; omega)]
  exact even_pos K M p q u

theorem actual_missing (d : ℕ) (a : Fin 3) :
    tensor (table K M) (actualPair K M d) [source a,mate a] = 1 := by
  rw [transfer_short K M (actual_short K M d)
    (by simp only [weight,source,mate,degree,mass_zero]; omega)]
  exact even_zero K M a

theorem actual_rotated {d : ℕ} (v : 1 ≤ d) (a : Fin 3) :
    tensor (table K M) (rho (actualPair K M d)) [query a,mate a] = 2 * cost K M := by
  have h : Before weight (7+2*d) (rho (actualPair K M d) - rho (pairSeeds K M)) := by
    intro j hj
    rw [← map_sub,rho_at,actual_short K M _ _ hj,mul_zero]
  rw [transfer_short K M h (by simp only [weight,query,mate,degree,first_order,mass_zero]; omega)]
  exact even_turn K M a

theorem actual_failure {d : ℕ} (v : 1 ≤ d) (a : Fin 3) :
    1/2 < ‖tensor (table K M) (rho (actualPair K M d)) [query a,mate a]‖ := by
  rw [actual_rotated K M v,← even_turn K M a]
  exact even_error K M a

end ReadingFit

#print axioms ReadingFit.transfer_short
#print axioms ReadingFit.actual_pass
#print axioms ReadingFit.actual_missing
#print axioms ReadingFit.actual_rotated
#print axioms ReadingFit.actual_failure
