import XuGap.Sprint170Quadratic
import XuGap.Sprint22LocalizedCover
import XuGap.Sprint103PhysicalTail
import Mathlib.Analysis.Normed.Module.Basic

/-! Physical evaluation, in four periodic coordinates. The test length
sigma applies to the quadratic sector only. Both sectors use the same
mesh, center rule, support bound and cover exponent. -/
noncomputable section
namespace XuGap.Sprint170
open Finset XuGap.Sprint22 XuGap.Sprint103
variable {F : Type*} [NormedAddCommGroup F]

/-- The contribution is assembled by actual vector sums at each root.
Only evaluated terms need support. No post-summation estimate is supplied. -/
def Localized (u : F) (d m B C : ℕ) (W A : ℝ) : Prop :=
  ∃ (l : Layer (d * m) m B C W A) (v : Site (d*m) → ℕ → F),
    (∀ o n, ‖v o n‖ = l.fee o n) ∧
    (∀ o, Summable (v o)) ∧ u = ∑ o, ∑' n, v o n

theorem Localized.bound {u : F} {d m B C : ℕ} [NeZero d] [NeZero m] {W A : ℝ}
    (h : Localized u d m B C W A) :
    ‖u‖ ≤ coverPrice B C * (m : ℝ)^4 * A * W := by
  obtain ⟨l,v,hv,_,rfl⟩ := h
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  refine (norm_sum_le _ _).trans (le_trans ?_ (l.total_le hm))
  unfold Layer.total
  apply sum_le_sum
  intro o _
  simp_rw [← hv]
  exact norm_tsum_le_tsum_norm (by simp_rw [hv]; exact l.at_root hm o)

def sigma (L : ℝ) (s : ℕ) := (1 + (s : ℝ))^2 / L^s

theorem child_sigma {L : ℝ} (hl : 0 < L) (s : ℕ) :
    sigma L (s+1) ≤ 4 / L * sigma L s := by
  unfold sigma
  rw [Nat.cast_succ, pow_succ L s, div_mul_div_comm, mul_comm L (L^s)]
  exact div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α := ℝ) s)])
    (by positivity)

/-- The reserve 17/18 pays all eight powers with an explicit constant. -/
theorem moment (s : ℕ) :
    (1 + (s : ℝ))^8 * (17 / 18)^s ≤ 150^8 := by
  have h : 150 + (s : ℝ) ≤ 150 * (1 + (1 / 150 : ℝ))^s := by
    induction s with
    | zero => norm_num
    | succ s ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) s]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((show 1 + (s : ℝ) ≤ 150 + s by linarith).trans h) 8)
    (by positivity : 0 ≤ (17 / 18 : ℝ)^s)).trans ?_
  rw [mul_pow, pow_right_comm (1 + (1 / 150 : ℝ)) s 8, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))

theorem mesh_cancel {L : ℝ} (hl : 0 < L) (s : ℕ) :
    (L^s)^4 * sigma L s ^ 4 * rate L ^ s ≤ 150^8 * (2 / L)^s := by
  have hh : L^s * sigma L s = (1 + (s : ℝ))^2 := by
    unfold sigma
    exact mul_div_cancel₀ _ (by positivity)
  rw [← mul_pow, hh, ← pow_mul, show 2 * 4 = 8 by rfl,
    show rate L = (17 / 18) * (2 / L) by unfold rate; ring, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (moment s) (by positivity)

/-- The old test length on the higher degrees. -/
def higher (L : ℝ) (s : ℕ) :=
  ((L^(-(9/10 : ℝ)))^s)^4 * ((L^(-slope (1/100)))^s)^3

theorem high_cancel {L : ℝ} (hl : 2 < L) (s : ℕ) :
    (L^s)^4 * higher L s * (L^(-(1/100 : ℝ)))^s ≤ (2 / L)^s := by
  have hL : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  unfold higher
  rw [← mul_assoc, balance h0 (1/100) 3 4 s]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ L^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by
      unfold gain slope
      norm_num)
    _ = 1 / L := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 2 / L := div_le_div_of_nonneg_right (by norm_num) h0.le

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.Localized.bound
#print axioms XuGap.Sprint170.child_sigma
#print axioms XuGap.Sprint170.moment
#print axioms XuGap.Sprint170.mesh_cancel
#print axioms XuGap.Sprint170.high_cancel
