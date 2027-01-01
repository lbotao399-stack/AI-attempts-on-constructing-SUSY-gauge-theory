import ChargeLimit.CubicTheorem

/-! Sup norms, ray scaling and total sizes for actual coarse link input. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

variable {A : Tree.Links N}

def vector (A : Tree.Links N) (e : Edge N) : Vec := fun a => A a e.2 e.1

lemma vector_bound (A : Tree.Links N) (e : Edge N) : ‖vector A e‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    (norm_le_pi_norm (A a e.2) e.1).trans ((norm_le_pi_norm (A a) e.2).trans (norm_le_pi_norm A a))

lemma total_nonneg (A : Tree.Links N) : 0 ≤ Forest.mass A := by
  rw [← seed_mass]
  exact nonneg _

lemma total_norm (A : Tree.Links N) : ‖A‖^2 ≤ Forest.mass A := by
  apply (Real.le_sqrt (norm_nonneg _) (total_nonneg A)).mp
  have h := Real.sqrt_nonneg (Forest.mass A)
  refine (pi_norm_le_iff_of_nonneg h).mpr fun a =>
    (pi_norm_le_iff_of_nonneg h).mpr fun d =>
      (pi_norm_le_iff_of_nonneg h).mpr fun x => ?_
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,← seed_mass]
  apply Real.sqrt_le_sqrt
  rw [← crossing A (x,d) a]
  exact Finset.single_le_sum (f:=fun i => (seed N A i)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

lemma total_smul (A : Tree.Links N) (t : ℝ) :
    Forest.mass (t • A) = t^2 * Forest.mass A := by
  rw [← seed_mass,← seed_mass,map_smul,Bounds.sq_smul]

end Coordinates

end ChargeLimit.Chart
