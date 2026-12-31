import ChargeLimit.WardWrap
import ChargeLimit.TailShell

/-! Transfer a physical coordinate difference to the periodic distance
without a wrap at the seam. Only that one coordinate must be in the box. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

lemma cast_abs (m : ℤ) : |(m:ℝ)| = (m.natAbs:ℝ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem distance_bound (ha : 0 < a) (hr : 4*R < (N:ℝ)*a) (u v : Lattice N) (i : Fin 4)
    (hu : |position a u i| ≤ R) (hv : |position a v i| ≤ R) :
    |position a u i - position a v i| ≤ a * (distance u v : ℝ) := by
  let m : ℤ := (u i).valMinAbs - (v i).valMinAbs
  have e : position a u i - position a v i = a * (m:ℝ) := by
    simp [position,m,mul_sub]
  have he : (u-v) i = (m : ZMod N.val) := by
    rw [Pi.sub_apply]
    simp only [m,Int.cast_sub,ZMod.coe_valMinAbs]
  have h : 2 * |a * (m:ℝ)| < (N:ℝ)*a := by
    rw [← e]
    linarith [abs_sub (position a u i) (position a v i)]
  have hm := LatticeWard.interior (N:=N) ha he h
  rw [e,abs_mul,abs_of_pos ha,cast_abs,← hm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Tail.coord u v i)) ha.le

def radius (a δ : ℝ) := ⌈δ/a⌉₊

lemma radius_pos (ha : 0 < a) (hd : 0 < δ) : 0 < radius a δ :=
  Nat.ceil_pos.mpr (div_pos hd ha)

lemma radius_le (ha : 0 < a) (hr : 4*R < (N:ℝ)*a) (u v : Lattice N)
    (hu : |position a u 3| ≤ R) (hv : |position a v 3| ≤ R)
    (hd : δ ≤ |position a u 3 - position a v 3|) :
    radius a δ ≤ distance u v := by
  rw [radius,Nat.ceil_le,div_le_iff₀ ha,mul_comm]
  exact hd.trans (distance_bound ha hr u v 3 hu hv)

end ChargeLimit.Separated
