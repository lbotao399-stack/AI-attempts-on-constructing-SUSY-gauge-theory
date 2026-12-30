import PairObserver.Weights

/-! A low multiplier supported strictly below the unit eigenspace. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (E : Resolution ι σ) {D : Matrix ι ι ℂ} {c : σ → ℝ} {u v : ℝ}

def reciprocal (u r : ℝ) : ℝ :=
  if r < u then (1-r^2)⁻¹ else 0

def inside (u r : ℝ) : ℝ := if r < u then 1 else 0

def interval (u v r : ℝ) : ℝ := if u ≤ r ∧ r < v then 1 else 0

def upper (v r : ℝ) : ℝ := if v ≤ r then 1 else 0

theorem reciprocal_pos {r : ℝ} (hr : 0 ≤ r) (hu : u ≤ 1/2) :
    0 ≤ reciprocal u r := by
  unfold reciprocal
  split
  · exact inv_nonneg.mpr (by nlinarith)
  · exact le_rfl

theorem reciprocal_value {r : ℝ} (hr : 0 ≤ r) (hu : u ≤ 1/2) :
    reciprocal u r * (1-r^2) = inside u r := by
  unfold reciprocal inside
  split
  · exact inv_mul_cancel₀ (by nlinarith)
  · rw [zero_mul]

theorem reciprocal_size {r : ℝ} (hr : 0 ≤ r) (hu : u ≤ 1/2) (hp : 0 ≤ u) :
    reciprocal u r * r ≤ 2*u := by
  unfold reciprocal
  split
  · rw [inv_mul_le_iff₀ (by nlinarith : 0 < 1-r^2)]
    nlinarith [mul_le_mul_of_nonneg_right (show r^2 ≤ 1/2 by nlinarith) hp]
  · rw [zero_mul]
    positivity

theorem split_masks (c : σ → ℝ) (h : u ≤ v) :
    diagonal E (inside u ∘ c) + diagonal E (interval u v ∘ c) +
      diagonal E (upper v ∘ c) = 1 := by
  rw [PairObserver.diagonal,PairObserver.diagonal,PairObserver.diagonal,← sum_add_distrib,← sum_add_distrib]
  refine Eq.trans ?_ E.whole
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,inside,interval,upper]
  by_cases a : c i < u
  · simp [a,not_le.mpr a,not_le.mpr (lt_of_lt_of_le a h)]
  by_cases b : c i < v
  · simp [a,b,le_of_not_gt a,not_le.mpr b]
  · simp [a,b,le_of_not_gt b]

theorem multiply_small (d : ∀ x i, ‖act D (act (E.P i) x)‖^2 =
      c i ^ 2 * ‖act (E.P i) x‖^2)
    (g : ∀ i, E.P i * D = D * E.P i)
    (hc : ∀ i, 0 ≤ c i) (hu : u ≤ 1/2) (hp : 0 ≤ u) :
    ‖diagonal E (reciprocal u ∘ c) * D‖ ≤ 2*u := by
  apply operator_test _ (by positivity)
  intro x
  rw [compose,diagonal_norm E _ (f:=reciprocal u ∘ c) (fun i => reciprocal_pos (hc i) hu),
    ← E.pythagoras x, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← compose,g,compose,d,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (reciprocal_pos (hc i) hu) (hc i)) (reciprocal_size (hc i) hu hp) 2)
    (sq_nonneg _)

#print axioms ParityRank.reciprocal
#print axioms ParityRank.inside
#print axioms ParityRank.interval
#print axioms ParityRank.upper
#print axioms ParityRank.reciprocal_pos
#print axioms ParityRank.reciprocal_value
#print axioms ParityRank.reciprocal_size
#print axioms ParityRank.split_masks
#print axioms ParityRank.multiply_small

end ParityRank
end
