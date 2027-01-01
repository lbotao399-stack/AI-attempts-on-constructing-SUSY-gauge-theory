import ChargeLimit.IRSinc

/-! A smooth desingularization valid through the doubler faces. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Screening (gap)

def denom (r : ℝ) (u : Space) :=
  (gap (z r u) * evenPart r u + ∑ i, oddPart r u i ^ 2) / (Dispersion.radius (z r u) + 1)

lemma unitary (r : ℝ) (u : Space) : Dispersion.Unitary (z r u) := Dispersion.phase_unitary _

lemma denom_eq (r : ℝ) (u : Space) : gap (z r u) = r^2 * denom r u := by
  have h := (unitary r u).radius_sq
  rw [energy,odd_eq] at h
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum] at h
  have hp := (unitary r u).pos
  rw [denom,← mul_div_assoc,eq_div_iff (by positivity),mul_add (r^2),mul_left_comm _ (gap _),
    ← even_eq,gap]
  unfold mass at h ⊢
  linarith

lemma z_zero (u : Space) : z 0 u = 1 := by
  ext i
  simp [z,phase]

lemma at_one : mass 1 = -1 ∧ sine 1 = 0 ∧ Dispersion.radius 1 = 1 ∧ gap 1 = 0 := by
  simp [gap,Dispersion.radius,energy,sine,mass,defect,Dispersion.decrement,funext_iff]

lemma odd_zero (u : Space) : oddPart 0 u = u.ofLp := by
  funext i
  simp [oddPart]

lemma denom_zero (u : Space) : denom 0 u = ‖u‖^2 / 2 := by
  rw [denom,z_zero,at_one.2.2.2,zero_mul,zero_add,at_one.2.2.1,odd_zero,Annulus.squares]
  norm_num

end ChargeLimit.Infrared
