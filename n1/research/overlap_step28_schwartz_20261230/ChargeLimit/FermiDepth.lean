import ChargeLimit.FermiIndex
import ChargeLimit.FermiSeries

/-! Summing a reflected frequency distance on the antiperiodic one-dimensional grid. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

variable {n : ℕ} [NeZero n] {x y : ZMod n}

def strip (x : ZMod n) := (Real.sqrt (depth x))⁻¹

lemma strip_pos (x : ZMod n) : 0 < strip x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast depth_pos x))

def enumeration (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun j := j.val
  invFun x := ⟨x.val,ZMod.val_lt _⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv x := ZMod.natCast_zmod_val x

lemma split_strip (i : Fin n) :
    strip (enumeration n i) ≤ radial i.val + radial i.rev.val := by
  have he : (enumeration n i).val = i.val := ZMod.val_natCast_of_lt i.isLt
  have hf : n - i.val = i.rev.val + 1 := by rw [Fin.val_rev]; omega
  unfold strip depth
  rw [he,hf]
  rcases le_total (i.val+1) (i.rev.val+1) with h|h
  · rw [min_eq_left h,Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_right (radial_pos _).le
  rw [min_eq_right h,Nat.cast_add,Nat.cast_one]
  exact le_add_of_nonneg_left (radial_pos _).le

lemma strip_sum (n : ℕ) [NeZero n] :
    ∑ x : ZMod n, strip x ≤ 4 * Real.sqrt n := by
  rw [← Equiv.sum_comp (enumeration n) strip]
  refine (Finset.sum_le_sum fun i _ => split_strip i).trans ?_
  have hr : (∑ i : Fin n, radial i.rev.val) = ∑ i : Fin n, radial i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin n => radial i.val)
  rw [Finset.sum_add_distrib,hr,Fin.sum_univ_eq_sum_range]
  linarith only [radial_sum n]

end ChargeLimit.Propagator
