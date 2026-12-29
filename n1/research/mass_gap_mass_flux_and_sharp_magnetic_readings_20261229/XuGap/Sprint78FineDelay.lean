import XuGap.Sprint78OriginalGrid

/-!
# Arbitrarily small relative error at a common delay
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable [NeZero n]

theorem fine_readings (s : Selection) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ (m : ℕ) [NeZero m], N ≤ m →
      ∀ {V : Config m} (d : Band V B), V ∈ patch (reference s.ε m) ((m:ℝ)⁻¹^4) →
      1-r ≤ ‖reader m 1‖ ∧ ‖reader m 1‖ ≤ 1+r ∧
      (m:ℝ)*‖bandDirac d.F (initial m 1) - signal m s.ε • sample m (neutralResponse 1)‖ ≤ r*s.ε := by
  let i := readingColumn 1
  obtain ⟨C,_,gram⟩ := preferred_gram i i
  obtain ⟨D,_,tay⟩ := response_taylor s.ε
  obtain ⟨L,hL⟩ := exists_nat_gt (C/r)
  have he := s.shift.1
  obtain ⟨M,hM⟩ := exists_nat_gt ((|2*B+s.D|+D)/(r*s.ε))
  refine ⟨max L M, ?_⟩
  intro m _ ge V d q
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  obtain ⟨l,u⟩ := max_le_iff.mp ge
  have a := (div_lt_iff₀ hr).mp (hL.trans_le (Nat.cast_le.mpr l))
  have h := (gram m).trans ((div_le_iff₀ hm).mpr (by linarith only [a]) : C/(m:ℝ) ≤ r)
  rw [if_pos rfl] at h
  change ‖1 - ⟪reader m 1,reader m 1⟫_ℂ‖ ≤ r at h
  have b := (abs_norm_sub_norm_le (1:ℂ) ⟪reader m 1,reader m 1⟫_ℂ).trans h
  rw [norm_one, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), abs_le] at b
  have wt : 1-r ≤ ‖reader m 1‖ ∧ ‖reader m 1‖ ≤ 1+r := by
    have z := norm_nonneg (reader m 1)
    constructor
    · by_cases k : ‖reader m 1‖ ≤ 1
      · nlinarith [b.2, mul_le_mul_of_nonneg_left k z]
      · linarith
    · nlinarith [b.1,sq_nonneg (‖reader m 1‖-1)]
  refine ⟨wt.1,wt.2,?_⟩
  have err := band_moved d s.hD.le s.words q (initial m 1)
  rw [show ‖initial m 1‖ = 1 from unit_opposite _, mul_one] at err
  have tr := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add err (tay m d.width 1))
  refine (mul_le_mul_of_nonneg_left tr hm.le).trans ?_
  have cost := (div_lt_iff₀ (mul_pos hr he)).mp (hM.trans_le (Nat.cast_le.mpr u))
  rw [← add_mul, ← mul_assoc, mul_comm (m:ℝ), mul_assoc, inv_pow,
    show (m:ℝ)*((m:ℝ)^2)⁻¹=(m:ℝ)⁻¹ by field_simp; ring, ← div_eq_mul_inv,
    div_le_iff₀ hm]
  linarith only [cost]

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.fine_readings
