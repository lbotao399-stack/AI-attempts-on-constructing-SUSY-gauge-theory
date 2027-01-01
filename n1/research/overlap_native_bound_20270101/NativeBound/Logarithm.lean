import NativeBound.Sums
import NativeBound.Early

/-! The reference inverse coupling grows with the logarithm of the physical contraction. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}

def depth (tr : Trajectory) (s : ℕ) : ℝ := Real.log (tr.a 0 / tr.a s)

theorem stretch_ge (m : Antitone tr.a) (s : ℕ) : 1 ≤ tr.a 0 / tr.a s :=
  (one_le_div (tr.a_pos _)).mpr (m (Nat.zero_le _))

theorem depth_mono (m : Antitone tr.a) : Monotone (depth tr) := by
  intro j k e
  exact Real.log_le_log (div_pos (tr.a_pos _) (tr.a_pos _))
    (div_le_div_of_nonneg_left (tr.a_pos _).le (tr.a_pos _) (m e))

theorem slow_log (m : Antitone tr.a) : Subpower tr (depth tr) := by
  refine ⟨fun n => Real.log_nonneg (stretch_ge m n),fun ε e => ?_⟩
  have x := tr.a_pos 0
  refine ⟨(tr.a 0 ^ ε) / ε,by positivity,fun n => ?_⟩
  have h := div_pos x (tr.a_pos n)
  have u := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h ε)
  rw [Real.log_rpow h,Real.div_rpow x.le (tr.a_pos n).le] at u
  rw [Real.rpow_neg (tr.a_pos n).le,div_mul_eq_mul_div,le_div_iff₀ e,mul_comm (depth tr n),
    ← div_eq_mul_inv]
  exact u.trans (sub_le_self _ zero_le_one)

def slope : ℝ := 11 / (3 * Real.pi ^ 2)

theorem slope_pos : 0 < slope := by unfold slope; positivity

def reference (tr : Trajectory) (x : ℝ) (s : ℕ) :=
  x + slope * depth tr s

theorem start_le (m : Antitone tr.a) (x : ℝ) (s : ℕ) :
    x ≤ reference tr x s :=
  le_add_of_nonneg_right (mul_nonneg slope_pos.le (slow_log m |>.nonneg _))

theorem reference_cost (m : Antitone tr.a) {x : ℝ} (p : 0 ≤ x) :
    Subpower tr (reference tr x) :=
  (constant tr p).add ((constant tr slope_pos.le).mul (slow_log m))

theorem reference_mono (m : Antitone tr.a) (x : ℝ) : Monotone (reference tr x) :=
  fun _ _ e => add_le_add_left (mul_le_mul_of_nonneg_left (depth_mono m e) slope_pos.le) x

end NativeBound

#print axioms NativeBound.stretch_ge
#print axioms NativeBound.depth_mono
#print axioms NativeBound.slow_log
#print axioms NativeBound.slope_pos
#print axioms NativeBound.start_le
#print axioms NativeBound.reference_cost
#print axioms NativeBound.reference_mono
