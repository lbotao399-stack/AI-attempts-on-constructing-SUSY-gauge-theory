import ChargeLimit.ModeBounds

/-! Centered odd momentum labels for all periods, including odd sizes and the point at pi. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

variable {n : ℕ} [NeZero n] {x y : ZMod n}

def label (x : ZMod n) : ℤ :=
  if 2*x.val < n then (x.val:ℤ) else (x.val:ℤ) - n

def level (x : ZMod n) : ℝ := 2*(label x:ℝ)+1

def depth (x : ZMod n) : ℕ := min (x.val+1) (n-x.val)

lemma depth_pos (x : ZMod n) : 0 < depth x :=
  lt_min (Nat.succ_pos _) (Nat.sub_pos_of_lt (ZMod.val_lt _))

lemma label_mod (x : ZMod n) : (label x : ZMod n) = x := by
  unfold label
  split <;> simp

lemma level_injective : Function.Injective (level (n:=n)) := by
  intro x y h
  unfold level at h
  have he : (label x:ℝ) = label y := by linarith
  have hz : label x = label y := by exact_mod_cast he
  rw [← label_mod x,← label_mod y,hz]

lemma level_range (x : ZMod n) : -(n:ℝ) < level x ∧ level x ≤ n := by
  have hv := ZMod.val_lt x
  have h : -(n:ℤ) < 2*label x + 1 ∧ 2*label x+1 ≤ n := by
    unfold label
    split <;> omega
  unfold level
  exact_mod_cast h

lemma depth_le (x : ZMod n) : (depth x:ℝ) ≤ |level x| := by
  have hv := ZMod.val_lt x
  have h : (depth x:ℤ) ≤ |2*label x+1| := by
    rw [le_abs]
    unfold depth label
    split <;> omega
  unfold level
  exact_mod_cast h

end ChargeLimit.Propagator
