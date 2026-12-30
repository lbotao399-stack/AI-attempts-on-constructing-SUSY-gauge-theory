import XuGap.WardResolventTrace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic differentiation in the squared shift

The direction is x ↦ t² exp(x). Its derivative is the squared
shift itself. This normalization fixes the factor of four.
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardResolvent

def scale (t x : ℝ) := t * Real.exp (x / 2)

theorem scale_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < scale t x := mul_pos ht (Real.exp_pos _)

theorem scale_zero (t : ℝ) : scale t 0 = t := by simp [scale]

theorem scale_sq (t x : ℝ) : scale t x ^ 2 = t^2 * Real.exp x := by
  rw [scale,mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem positive {t : ℝ} (ht : 0 < t) :
    0 < pressure A 1 t := by
  have h := pressure_pow A Nat.one_pos t
  by_contra! hh
  rw [le_antisymm hh (pressure_nonneg _ _ _),zero_pow (by decide : 4*1 ≠ 0)] at h
  exact (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => band_pos A 1 t ht i)).ne' h.symm

theorem full_log {t : ℝ} (ht : 0 < t) :
    Real.log (pressure A 1 t) = (∑ i, Real.log (band A 1 t i)) / 4 := by
  have h := congrArg Real.log (pressure_pow A Nat.one_pos t)
  rw [Real.log_pow,Real.log_prod _ _ (fun i _ => (band_pos A 1 t ht i).ne')] at h
  push_cast at h
  linarith

theorem band_log {t : ℝ} (ht : 0 < t) (x : ℝ) (i : I) :
    HasDerivAt (fun y => Real.log (band A 1 (scale t y) i))
      (fraction A 1 (scale t x) i) x := by
  have h : HasDerivAt (fun y => band A 1 (scale t y) i) (scale t x ^ 2) x := by
    simp only [band,pow_one,mul_one,scale_sq]
    exact ((Real.hasDerivAt_exp x).const_mul (t^2)).const_add (levels A i)
  exact h.log (band_pos _ _ _ (scale_pos ht x) i).ne'

theorem scale_deriv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => pressure A 1 (scale t y))
      (pressure A 1 (scale t x) * penalty A 1 (scale t x)) x := by
  have h : HasDerivAt (fun y => Real.log (pressure A 1 (scale t y)))
      (penalty A 1 (scale t x)) x := by
    simp_rw [full_log A (scale_pos ht _),first_count]
    exact (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => band_log A ht x i).div_const _
  have he := h.exp
  simp_rw [Real.exp_log (positive A (scale_pos ht _))] at he
  exact he

#print axioms XuGap.WardResolvent.scale
#print axioms XuGap.WardResolvent.scale_pos
#print axioms XuGap.WardResolvent.scale_zero
#print axioms XuGap.WardResolvent.scale_sq
#print axioms XuGap.WardResolvent.positive
#print axioms XuGap.WardResolvent.full_log
#print axioms XuGap.WardResolvent.band_log
#print axioms XuGap.WardResolvent.scale_deriv

end XuGap.WardResolvent
