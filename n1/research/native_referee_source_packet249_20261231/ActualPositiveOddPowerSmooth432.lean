import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Ring.Parity

open scoped ContDiff
namespace ActualCompactPrimitiveIBP
noncomputable section

theorem actualPositiveOddPowerEq (n : ℕ) (hn : Odd n) (t : ℝ) :
    (if 0≤t then t^n else 0)=
      (t^n+(t^(2:ℕ))^((n:ℝ)/2))/2 := by
  have he : (t^(2:ℕ))^((n:ℝ)/2)=|t|^n := by
    calc
      _ = (|t|^(2:ℕ))^((n:ℝ)/2) := by rw [sq_abs]
      _ = |t|^((2:ℝ)*((n:ℝ)/2)) := by
        exact (Real.rpow_natCast_mul (abs_nonneg t) 2 ((n:ℝ)/2)).symm
      _ = _ := by rw [show (2:ℝ)*((n:ℝ)/2)=n by ring,Real.rpow_natCast]
  rw [he]
  by_cases ht : 0≤t
  · rw [if_pos ht,abs_of_nonneg ht]; ring
  · rw [if_neg ht,abs_of_neg (lt_of_not_ge ht),hn.neg_pow]; ring

theorem actualPositiveOddPowerSmooth (n k : ℕ) (hn : Odd n) (hk : 2*k≤n) :
    ContDiff ℝ k (fun t:ℝ=>if 0≤t then t^n else 0) := by
  have hk' : (k:ℝ)≤(n:ℝ)/2 := by
    have hcast : 2*(k:ℝ)≤(n:ℝ) := by exact_mod_cast hk
    linarith
  have hpow : ContDiff ℝ k (fun t:ℝ=>(t^(2:ℕ))^((n:ℝ)/2)) :=
    (Real.contDiff_rpow_const_of_le hk').comp (contDiff_id.pow 2)
  have he : (fun t:ℝ=>if 0≤t then t^n else 0)=
      fun t:ℝ=>(t^n+(t^(2:ℕ))^((n:ℝ)/2))/2 := by
    funext t
    exact actualPositiveOddPowerEq n hn t
  rw [he]
  exact ((contDiff_id.pow n).add hpow).div_const 2
end
end ActualCompactPrimitiveIBP
#print axioms ActualCompactPrimitiveIBP.actualPositiveOddPowerEq
#print axioms ActualCompactPrimitiveIBP.actualPositiveOddPowerSmooth
