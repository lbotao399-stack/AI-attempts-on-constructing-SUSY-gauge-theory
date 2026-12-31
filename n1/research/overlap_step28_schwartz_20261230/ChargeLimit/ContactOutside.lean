import ChargeLimit.ContactBetween
import ChargeLimit.ContactRemote

/-! A translated off-grid probe with fixed trace. It lies beyond the
last represented coordinate whatever the seam convention at N/2. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

open SchwartzKernel

namespace Blind
variable {a : ℝ}

lemma position_le (ha : 0 < a) (x : Lattice N) (i : Fin 4) :
    position a x i ≤ (N:ℝ)*a := by
  have hb : (x i).valMinAbs ≤ (N.val:ℤ) := by
    have h := (x i).natAbs_valMinAbs_le
    omega
  change a * ((x i).valMinAbs:ℝ) ≤ _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) ha.le

lemma beyond (N : ℕ+) (ha : 0 < a) :
    Cubes.quadrature N a (Cubes.diagonal (move (axis ((N:ℝ)*a)) seed)) = 0 := by
  refine grid_zero _ _ _ fun x => ?_
  by_contra hh
  have ht := (seed_gap (x:=position a x - axis ((N:ℝ)*a)) hh).1
  rw [PiLp.sub_apply,axis_apply] at ht
  exact (not_lt_of_ge (position_le ha x 0)) (sub_pos.mp ht)

lemma remote_cost {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    sn m (move (axis r) seed) ≤ r^m * (2^m * (2^m * sn m seed)) := by
  refine (move_cost _ _ _).trans ?_
  have hr' : 0 < r := zero_lt_one.trans_le hr
  rw [axis_norm hr'.le,← mul_assoc (r^m) (2^m),← mul_pow r 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (mul_nonneg (by positivity) (sn_nonneg m seed))

end Blind
end ChargeLimit.Contact
