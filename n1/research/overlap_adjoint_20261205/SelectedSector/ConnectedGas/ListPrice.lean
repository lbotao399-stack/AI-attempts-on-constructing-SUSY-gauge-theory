import ConnectedGas.Tape

/-! For one ordered word sum the absolute output coefficients after signed contraction. Keep all the assigned chain sizes and the individual path reserve. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m a : ℕ} [NeZero m] {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site m}
    {Z : Y → ActualFiniteSU2OverlapU01.Site m}
    (D : letter A C k → chains m)
    [Fintype Y] [LinearOrder Y] (g : assigned A C k U X Z a D)
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s) (o : A.cap s) (sq : squareRows C.price q)

def chainsCost (v : List (letter A C k)) :=
  (v.map (fun t => Real.exp (((D t).size:ℝ) + remainder A C k t.2))).prod

omit [Fintype Y] [LinearOrder Y] in
theorem chains_word (τ : assignment A C k key) :
    chainsCost A C k D (word A C k key τ) = reserved A C k key D τ := by
  rw [chainsCost,word,List.map_map,List.finRange,List.map_ofFn,List.prod_ofFn,
    reserved,Nat.cast_sum,← Finset.sum_add_distrib,Real.exp_sum]
  rfl

include g ha hh hs o sq in
theorem list_bound (v : List (letter A C k)) (z : Finset Y → Ω) :
    (∑ y, chainsCost A C k D v * ‖actualOutputCoefficient y (reduced A C k h (z y) v)‖) ≤
      bill A C k s q h v := by
  by_cases ok : admissible A C k v
  · obtain ⟨e,t,eq⟩ := list_keys A C k v ok
    simp only [reduced,if_pos ok,eq,chains_word,state_read A C k _ hh,billed]
    exact (Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_right
      (reserve_le A C k e g t) (norm_nonneg _))).trans
      (output_bound A C k e ha hh zero_le_one hs o sq t z)
  · simp only [reduced,if_neg ok,map_zero,norm_zero,mul_zero,Finset.sum_const_zero]
    exact bill_nn A C k hs hh.le q _

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.chainsCost
#print axioms XuGap.ConnectedGas.chains_word
#print axioms XuGap.ConnectedGas.list_bound
