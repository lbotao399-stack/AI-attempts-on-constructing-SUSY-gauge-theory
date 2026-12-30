import TwistedVacuum.Semigroup

/-! An ordered product of disjoint holes fixes the phase of the empty vector. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]
variable {I : Type}

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem pair_nilpotent {a : A} (h : a * a = 0) : exponential a = 1 + a := by
  unfold exponential
  simp only [NormedSpace.exp_eq_tsum]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  intro k hk
  have hz : a ^ k = 0 := pow_eq_zero_of_le
    (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)) (by rw [sq,h])
  rw [hz,smul_zero]

omit [NormedAlgebra ℂ A] in
theorem pair_sum_exp {a b : A} (h : Commute a b) :
    exponential (a+b) = exponential a * exponential b :=
  NormedSpace.exp_add_of_commute h

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem commute_list {x : A} {l : List I} {v : I → A} (h : ∀ i ∈ l, Commute x (v i)) :
    Commute x (l.map v).sum ∧ Commute x (l.map v).prod := by
  have he : ∀ y ∈ l.map v, Commute x y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact h i hi
  exact ⟨Commute.list_sum_right x _ he,Commute.list_prod_right _ x he⟩

structure Oriented (ω : A →L[ℂ] ℂ) (u v : I → A) : Prop where
  up : ∀ i, u i * u i = 0
  down : ∀ i, v i * v i = 0
  uu : ∀ i j, i ≠ j → Commute (u i) (u j)
  vv : ∀ i j, i ≠ j → Commute (v i) (v j)
  uv : ∀ i j, i ≠ j → Commute (u i) (v j)
  refill : ∀ i T, ω (T * (u i * v i)) = ω T

#print axioms TwistedVacuum.pair_nilpotent
#print axioms TwistedVacuum.pair_sum_exp
#print axioms TwistedVacuum.commute_list
#print axioms TwistedVacuum.Oriented

end TwistedVacuum
end
