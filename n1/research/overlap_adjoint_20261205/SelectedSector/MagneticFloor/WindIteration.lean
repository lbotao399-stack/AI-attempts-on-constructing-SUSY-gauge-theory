import SelectedSector.FixedLevel
import SelectedSector.WindingCost

/-! Vacuum energy (3). First pay the exact finite interval, with
an arbitrary nonnegative error at the last level. The gain at
each step may grow exponentially in the level. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D b c B : ℝ} {s N : ℕ}

theorem wind_interval (hD : 0 ≤ D) {d r : ℕ → ℝ}
    (pos : ∀ j, 0 ≤ d j) (top : d N ≤ r N)
    (down : ∀ j < N, d j ≤ Real.exp (D*((j:ℝ)+1)) * d (j+1) + r j)
    (hs : s ≤ N) :
    Real.exp (D*(s:ℝ)^2) * d s ≤
      ∑ j ∈ Finset.Ico s (N+1), Real.exp (D*(j:ℝ)^2) * r j := by
  refine Nat.decreasingInduction
    (motive:=fun t _ => Real.exp (D*(t:ℝ)^2) * d t ≤
      ∑ j ∈ Finset.Ico t (N+1), Real.exp (D*(j:ℝ)^2) * r j) ?_ ?_ hs
  · intro j hj ih
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_lt hj),add_comm]
    exact (weighted_step hD (pos (j+1)) (down j hj)).trans (add_le_add ih le_rfl)
  · change Real.exp (D*(N:ℝ)^2) * d N ≤ ∑ j ∈ Finset.Ico N (N+1), Real.exp (D*(j:ℝ)^2) * r j
    rw [Finset.sum_Ico_succ_top (le_refl N),Finset.Ico_self,Finset.sum_empty,zero_add]
    exact mul_le_mul_of_nonneg_left top (Real.exp_pos _).le

theorem wind_tail (hD : 0 ≤ D) (hb : 1 < b) (hc : 0 < c) (hB : 0 ≤ B)
    {d : ℕ → ℝ} (pos : ∀ j, 0 ≤ d j)
    (top : d N ≤ B * Real.exp (-(c*b^N)))
    (down : ∀ j < N, d j ≤ Real.exp (D*((j:ℝ)+1)) * d (j+1) + B * Real.exp (-(c*b^j)))
    (hs : s ≤ N) :
    d s ≤ (∑' j : ℕ, Real.exp (D*(j:ℝ)^2) * (B * Real.exp (-(c/2*b^j)))) *
      Real.exp (-(c/2*b^s)) := by
  have lead : d s ≤ Real.exp (D*(s:ℝ)^2) * d s :=
    le_mul_of_one_le_left (pos _) (Real.one_le_exp_iff.mpr (by positivity))
  refine lead.trans ((wind_interval (r:=fun j => B * Real.exp (-(c*b^j))) hD pos top down hs).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((winding_summable hb (half_pos hc) D B).sum_le_tsum (Finset.Ico s (N+1))
      (fun _ _ => by positivity)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_assoc,mul_assoc B,←Real.exp_add]
  have le := pow_le_pow_right₀ hb.le (Finset.mem_Ico.mp hj).1
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left le hc.le])) hB) (Real.exp_pos _).le

#print axioms XuGap.SelectedSector.wind_interval
#print axioms XuGap.SelectedSector.wind_tail
end XuGap.SelectedSector
