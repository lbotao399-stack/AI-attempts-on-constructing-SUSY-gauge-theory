import XuGap.FilledScale

/-!
# Uniform majorants and the radii

An early polynomial loss is paid only a fixed number of times.
At late levels use one bound for both kinds of arrays and
a stronger one for mixed arrays and scalars.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {S : Scale} (O : Onset S)

def Onset.cap (l : ℕ) : ℝ :=
  if l < O.start then O.K ^ (O.start - l) else exp (-S.a l)

def Onset.mixed (l : ℕ) : ℝ :=
  if l < O.start then O.K ^ (O.start - l) else exp (-S.A l)

def Onset.radius (ρ : ℝ) (l : ℕ) : ℝ := ρ * exp (-S.H (max l O.start))

theorem Onset.cap_pos (l : ℕ) : 0 < O.cap l := by
  unfold Onset.cap
  split
  · exact pow_pos (zero_lt_one.trans_le O.hK) _
  · exact exp_pos _

theorem Onset.mixed_pos (l : ℕ) : 0 < O.mixed l := by
  unfold Onset.mixed
  split
  · exact pow_pos (zero_lt_one.trans_le O.hK) _
  · exact exp_pos _

theorem Onset.mix_le (l : ℕ) : O.mixed l ≤ O.cap l := by
  unfold Onset.mixed Onset.cap
  split
  · exact le_rfl
  · next h => exact exp_le_exp.mpr (neg_le_neg (O.decay _ (le_of_not_gt h)))

theorem Onset.cap_le (l : ℕ) : O.cap l ≤ O.K ^ (O.start - l) := by
  unfold Onset.cap
  split
  · exact le_rfl
  · exact (exp_le_one_iff.mpr (neg_nonpos.mpr (S.apos l))).trans (one_le_pow₀ O.hK)

theorem Onset.local_le (l : ℕ) : exp (-S.a l) ≤ O.cap l := by
  unfold Onset.cap
  split
  · exact (exp_le_one_iff.mpr (neg_nonpos.mpr (S.apos l))).trans (one_le_pow₀ O.hK)
  · exact le_rfl

theorem Onset.early_cap {l : ℕ} (h : l < O.start) :
    (S.T l + 2) * O.cap (l+1) ≤ O.mixed l := by
  rw [Onset.mixed, if_pos h,
    show O.start - l = O.start - (l+1) + 1 by omega, pow_succ']
  exact mul_le_mul (O.early _ h) (O.cap_le _) (O.cap_pos _).le (zero_le_one.trans O.hK)

theorem Onset.radius_pos {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ) : 0 < O.radius ρ l :=
  mul_pos hρ (exp_pos _)

theorem Onset.radius_le {ρ : ℝ} (hρ : 0 ≤ ρ) (l : ℕ) :
    O.radius ρ l ≤ ρ * exp (-S.H l) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg <| S.Hmono (le_max_left _ _))) hρ

theorem Onset.radius_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (l : ℕ) :
    O.radius ρ l ≤ O.radius ρ 0 := by
  unfold Onset.radius
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg <|
    S.Hmono (max_le_max (Nat.zero_le l) le_rfl))) hρ

theorem Onset.radius_fixed {ρ : ℝ} (hρ : 0 ≤ ρ) {l : ℕ} (h : O.start ≤ l) :
    O.radius ρ 0 ≤ O.radius ρ (l+1) * exp (S.H (l+1)) := by
  rw [Onset.radius, Onset.radius, max_eq_left (show O.start ≤ l+1 by omega),
    mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  exact mul_le_of_le_one_right hρ (exp_le_one_iff.mpr (neg_nonpos.mpr (S.Hpos _)))

#print axioms XuGap.Filled.Onset.cap
#print axioms XuGap.Filled.Onset.mixed
#print axioms XuGap.Filled.Onset.radius
#print axioms XuGap.Filled.Onset.cap_pos
#print axioms XuGap.Filled.Onset.mixed_pos
#print axioms XuGap.Filled.Onset.mix_le
#print axioms XuGap.Filled.Onset.cap_le
#print axioms XuGap.Filled.Onset.local_le
#print axioms XuGap.Filled.Onset.early_cap
#print axioms XuGap.Filled.Onset.radius_pos
#print axioms XuGap.Filled.Onset.radius_le
#print axioms XuGap.Filled.Onset.radius_zero
#print axioms XuGap.Filled.Onset.radius_fixed

end XuGap.Filled
