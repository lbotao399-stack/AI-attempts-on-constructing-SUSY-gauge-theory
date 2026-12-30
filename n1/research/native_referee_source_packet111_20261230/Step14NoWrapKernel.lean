import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Paper.APCoverKernel

/-- If x is a centered representative, a nonzero period translation lies
outside the strict centered interval. -/
theorem coordinate_noWrap (d x : ℝ) (hd : 0<d) (hx : |x|≤d/2)
    (n : ℤ) (hn : n≠0) : d/2≤|x+d*(n:ℝ)| := by
  have hz : (1:ℤ)≤|n| := Int.one_le_abs hn
  have hnabs : (1:ℝ)≤|(n:ℝ)| := by exact_mod_cast hz
  have hbound := abs_sub (x+d*(n:ℝ)) x
  rw [show x+d*(n:ℝ)-x=d*(n:ℝ) by ring,abs_mul,abs_of_pos hd] at hbound
  have hlow := mul_le_mul_of_nonneg_left hnabs hd.le
  nlinarith

/-- Actual ZMod valMinAbs representative has the half-period coordinate bound. -/
theorem centered_lattice_coordinate {N : ℕ} [NeZero N] (a : ℝ) (ha : 0<a)
    (x : ZMod N) : |a*(x.valMinAbs:ℝ)|≤(N:ℝ)*a/2 := by
  rw [abs_mul,abs_of_pos ha]
  have hn : 2*x.valMinAbs.natAbs≤N := by
    have h := ZMod.natAbs_valMinAbs_le x
    omega
  have hni : (2:ℤ)*(x.valMinAbs.natAbs:ℤ)≤(N:ℤ) := by exact_mod_cast hn
  rw [← Int.abs_eq_natAbs] at hni
  have hn' : (2:ℝ)*|(x.valMinAbs:ℝ)|≤(N:ℝ) := by exact_mod_cast hni
  have hh := mul_le_mul_of_nonneg_left hn' ha.le
  nlinarith

#print axioms coordinate_noWrap
#print axioms centered_lattice_coordinate
end Paper.APCoverKernel
