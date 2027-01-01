import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! One pair of current tests and one nested-flux experiment at a fixed q.
The readings here include the free normalization of each row. -/
namespace ChargeCalibration
open scoped ComplexConjugate

structure Direction where
  σ : ℂ
  τ : ℂ
  unit : ‖σ‖^2 + ‖τ‖^2 = 1

structure Readings where
  S : ℂ
  T : ℂ
  Z : ℂ
  SS : ℂ
  ST : ℂ
  TS : ℂ
  TT : ℂ

def Conserved (w : Direction) (v : Readings) : Prop :=
  w.σ * v.S + w.τ * v.T = 0

structure Close (v : Readings) (B δ : ℝ) : Prop where
  S : ‖v.S‖ ≤ δ
  T : ‖v.T - 1‖ ≤ δ
  Z : ‖v.Z - 1‖ ≤ δ
  SS : ‖v.SS - 1‖ ≤ δ
  ST : ‖v.ST‖ ≤ B
  TS : ‖v.TS‖ ≤ B
  TT : ‖v.TT‖ ≤ B

variable {w : Direction} {v : Readings} {B δ : ℝ}

theorem test_floor {z : ℂ} (h : ‖z - 1‖ ≤ δ) (hd : δ ≤ 1/2) :
    1/2 ≤ ‖z‖ := by
  have hl := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one, norm_sub_rev] at hl
  linarith

theorem transverse (h : Conserved w v) (hc : Close v B δ) (hd : δ ≤ 1/2) :
    ‖w.τ‖ ≤ 2 * δ * ‖w.σ‖ := by
  have ht : w.τ * v.T = -(w.σ * v.S) := by
    unfold Conserved at h
    linear_combination h
  have he := congrArg norm ht
  rw [norm_neg, norm_mul, norm_mul] at he
  have hlow := mul_le_mul_of_nonneg_left (test_floor hc.T hd) (norm_nonneg w.τ)
  have hhigh := mul_le_mul_of_nonneg_left hc.S (norm_nonneg w.σ)
  nlinarith

theorem current_floor (h : Conserved w v) (hc : Close v B δ) (hd : δ ≤ 1/2) :
    1/2 ≤ ‖w.σ‖^2 ∧ 1/2 ≤ ‖w.σ‖ := by
  have hτ : ‖w.τ‖ ≤ ‖w.σ‖ :=
    (transverse h hc hd).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
  have hu := w.unit
  constructor
  · linarith
  · nlinarith [norm_nonneg w.σ]

theorem small_error (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hs : 64 * B * δ ≤ 1) :
    δ ≤ 1/2 := by nlinarith

end ChargeCalibration

#print axioms ChargeCalibration.test_floor
#print axioms ChargeCalibration.transverse
#print axioms ChargeCalibration.current_floor
#print axioms ChargeCalibration.small_error
