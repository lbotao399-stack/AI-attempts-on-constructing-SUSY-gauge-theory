import XuGap.Sprint103Collision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GeomSum

/-! Scalar Taylor degree, exterior degree and differentiated link order are
independent. The input to this sum is the localized four-dimensional shell
bound, with the rooted cost still evaluated on the actual whole chain. -/
noncomputable section
namespace XuGap.Sprint103
open Finset Real

def slope (ε : ℝ) := 1/2 - 2*ε

def gain (ε : ℝ) (k m : ℕ) : ℝ :=
  ε + slope ε * k + 9/10 * m - 4

def charge (j P D B : ℝ) :=
  B * ((1 + D) * (2 * P * j^2) + 8 * P * j^2) + 4 * P * j^2

/-- An inverse loss L^ε and a change of radius L^slope leave ε on the odd
column and 3ε on each step of the return of the even pair reading. -/
theorem budget (ε : ℝ) :
    4 - 7/2 - ε - slope ε = ε ∧
    4 - 3 - ε - 2*slope ε = 3*ε ∧
    1 - 9/10 - 2*slope ε = -9/10 + 4*ε ∧
    1/2 - 2*slope ε = -1/2 + 4*ε ∧
    1 - 3*slope ε = -1/2 + 6*ε := by
  unfold slope
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem balance {L : ℝ} (hl : 0 < L) (ε : ℝ) (k m s : ℕ) :
    (L^s)^4 * ((L^(-(9/10 : ℝ)))^s)^m * ((L^(-slope ε))^s)^k *
      (L^(-ε))^s = (L^(-gain ε k m))^s := by
  rw [← rpow_natCast L s]
  simp only [← rpow_mul_natCast hl.le, ← rpow_add hl]
  unfold gain
  congr 1
  push_cast
  ring

/-- m=4 recovers the original total Taylor prescription. At k≥9 even
m=0 pays the mesh. The estimates for smaller m do not change the scheme. -/
theorem thresholds {ε : ℝ} (he : ε ≤ 1/100) {k : ℕ} :
    (2 ≤ k → 57/100 ≤ gain ε k 4) ∧
    (3 ≤ k → 15/100 ≤ gain ε k 3) ∧
    (5 ≤ k → 21/100 ≤ gain ε k 2) ∧
    (7 ≤ k → 27/100 ≤ gain ε k 1) ∧
    (9 ≤ k → 33/100 ≤ gain ε k 0) := by
  have ha : 0 ≤ slope ε := by unfold slope; linarith
  have mono (i : ℕ) (hi : i ≤ k) : slope ε * i ≤ slope ε * k :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) ha
  unfold gain
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    have hz := mono _ h
    unfold slope at hz ⊢
    norm_num at hz ⊢
    linarith only [he, hz]

/-- A post-shell bill. T contains the profile, cover and initial mesh
constants. For each N the same c supplies both reentry and the scalar. -/
theorem physical_tail {L ε j P D B T : ℝ} {N k m : ℕ} {c : Costs}
    (hL : 1 < L) (hT : 0 ≤ T) (h : Chain c N (L^(-ε)) j P D B)
    (hg : 0 < gain ε k m) (d : ℕ) (bill : ℕ → ℝ)
    (loc : ∀ s < N, bill s ≤
      T * ((L^s)^4 * ((L^(-(9/10 : ℝ)))^s)^m * ((L^(-slope ε))^s)^k) * c.W s) :
    ∑ s ∈ Ico d N, bill s ≤
      T * charge j P D B * ((L^(-gain ε k m))^d / (1 - L^(-gain ε k m))) := by
  have hl : 0 < L := lt_trans zero_lt_one hL
  have hr : L^(-gain ε k m) < 1 := by
    rw [rpow_def_of_pos hl]
    exact exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (log_pos hL) (neg_neg_of_pos hg))
  have hc : 0 ≤ charge j P D B := by
    have hp := h.P0
    have hd := h.D0
    have hb := h.B0
    unfold charge
    positivity
  have step (s : ℕ) (hs : s ∈ Ico d N) :
      bill s ≤ T * charge j P D B * (L^(-gain ε k m))^s := by
    have hi := (mem_Ico.mp hs).2
    refine (loc s hi).trans ((mul_le_mul_of_nonneg_left (h.scalar hi) (by positivity)).trans_eq ?_)
    rw [← balance hl ε k m s]
    unfold charge
    ring
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (geom_sum_Ico_le_of_lt_one (rpow_nonneg hl.le _) hr) (mul_nonneg hT hc)

end XuGap.Sprint103
end

#print axioms XuGap.Sprint103.budget
#print axioms XuGap.Sprint103.balance
#print axioms XuGap.Sprint103.thresholds
#print axioms XuGap.Sprint103.physical_tail
