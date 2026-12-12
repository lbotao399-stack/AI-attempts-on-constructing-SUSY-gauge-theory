import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Exact finite consequences, not a Wilson correlation or continuum estimate. -/
namespace D06OrientedSoft172

theorem spectral_difference (s x t : ℚ) (hs : s ≠ 0) (h : x+t ≠ 0) :
    1/s - (x/(x+t))/s = (t/(x+t))/s := by
  field_simp [hs,h]
  ring

theorem pair_rank_decay (n : ℕ) :
    (n : ℚ)*(1/2 : ℚ)^n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (1/2 : ℚ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Nat.cast_succ,pow_succ]
    nlinarith

theorem marked_soft_rank_decay (n : ℕ) :
    (n : ℚ)*(3/4 : ℚ)^n ≤ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (3/4 : ℚ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Nat.cast_succ,pow_succ]
    nlinarith

theorem rooted_hs_amgm (a b : ℚ) :
    2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem saturated_single_pair_square (v u : ℚ) (hv : v ≠ 0) (hu : u ≠ 0) :
    (v/u)*(1/v)^2 = 1/(u*v) := by
  field_simp [hv,hu]

theorem trace_commutator_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H X : Matrix ι ι ℚ) (h : S*H=H*S) :
    Matrix.trace (S*(H*X-X*H)) = 0 := by
  rw [Matrix.mul_sub,Matrix.trace_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc S X H, Matrix.trace_mul_comm (S*X) H,
    ← Matrix.mul_assoc H S X, h, sub_self]

theorem trace_relative_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H Y F : Matrix ι ι ℚ) (p : ℚ)
    (h₁ : S*H=p • F) (h₂ : H*S=p • F) :
    Matrix.trace (S*(H*Y+Y*H)) = 2*p*Matrix.trace (F*Y) := by
  rw [Matrix.mul_add,Matrix.trace_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc S Y H, Matrix.trace_mul_comm (S*Y) H,
    ← Matrix.mul_assoc H S Y, h₁,h₂, Matrix.smul_mul, Matrix.trace_smul]
  ring

theorem flat_twisted_mass_floor (m w c : ℚ) (hm : -1 ≤ m)
    (hw : 0 ≤ w) (hc : 0 ≤ c) :
    m^2 ≤ m^2+2*(1+m)*w+2*c := by
  have h : 0 ≤ (1+m)*w := mul_nonneg (by linarith) hw
  linarith

theorem held_normalized_sign_response (ρ : ℚ) (hρ : ρ ≠ 0) :
    (3*ρ/16 - (3/16)*(ρ/2))/(ρ/2) = 3/16 := by
  field_simp [hρ]
  ring

#print axioms flat_twisted_mass_floor
#print axioms held_normalized_sign_response
#print axioms spectral_difference
#print axioms pair_rank_decay
#print axioms marked_soft_rank_decay
#print axioms rooted_hs_amgm
#print axioms saturated_single_pair_square
#print axioms trace_commutator_zero
#print axioms trace_relative_tangent
end D06OrientedSoft172
