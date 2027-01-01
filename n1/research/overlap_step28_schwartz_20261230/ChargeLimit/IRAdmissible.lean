import ChargeLimit.IRDomain

/-! The compact set avoids every periodic origin, including at the endpoints. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis)
variable {p : Data}

lemma left_safe (h : p ∈ zone j) : Safe p.1 p.2.1 := by
  refine ⟨norm_ne_zero_iff.mp (by rw [h.2.1]; norm_num),fun k => ?_⟩
  exact (h.2.2.2.2.2 k).trans_lt (by linarith [Real.pi_pos])

lemma axis_apply (j k : Fin 4) : axis j k = if k = j then 1 else 0 :=
  PiLp.single_apply 2 ℝ j 1 k

lemma right_safe (h : p ∈ zone j) :
    Safe p.1 (p.2.1 + p.2.2 • axis j) := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := h
  refine ⟨norm_ne_zero_iff.mp (by linarith),fun k => ?_⟩
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis_apply,mul_add]
  split_ifs
  · rw [mul_one]
    exact (abs_add_le _ _).trans_lt (by linarith [hc k,Real.pi_pos])
  rw [mul_zero,mul_zero,add_zero]
  linarith [hc k,Real.pi_pos]

lemma regular (i : Fin 4) (h : p ∈ zone j) : ContDiffAt ℝ ∞ (model i j) p :=
  model_smooth _ _ (left_safe h) (right_safe h)

lemma axis_offset (j : Fin 4) (s : ℝ) :
    (s • axis j).ofLp = offset j s := by
  funext k
  rw [PiLp.smul_apply,smul_eq_mul,axis_apply,offset]
  split_ifs <;> simp

end ChargeLimit.Infrared
