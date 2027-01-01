import ChargeLimit.HaarAxes

/-! The axis itself is fixed, and the two rotations compose in the required order. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

open Thermal.Model (inward)
open Adapter (old)
open Matrix

lemma fixed_axis (i : Fin 3) (t : ℝ) : inward (old i t) (pauli i) = pauli i := by
  have he : pauli i * (old i t).val = (old i t).val * pauli i := by
    simp only [old,arc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one]
  have hl : ((old i t)⁻¹).val * (old i t).val = 1 :=
    congrArg (fun g : SU2 => g.val) (inv_mul_cancel (old i t))
  rw [inward,Matrix.mul_assoc,he,← Matrix.mul_assoc,hl,Matrix.one_mul]

lemma inward_mul (g h : SU2) (X : Mat) : inward (g*h) X = inward h (inward g X) := by
  rw [inward,_root_.mul_inv_rev,inward,inward]
  change (h⁻¹).val * (g⁻¹).val * X * (g.val * h.val) = _
  simp only [Matrix.mul_assoc]

lemma inward_sum (g : SU2) (a b : ℂ) (X Y : Mat) :
    inward g (a • X + b • Y) = a • inward g X + b • inward g Y := by
  simp only [inward,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma old_add (i : Fin 3) (s t : ℝ) : old i (s+t) = old i s * old i t := by
  rw [old,old,old,mul_add,arc_add]

lemma old_link (v : Vec) : link v = old 0 (v 0) * old 1 (v 1) * old 2 (v 2) := by
  simp only [link,Tree.chart,Tree.axis,mul_one]

end ChargeLimit.LocalHaar
