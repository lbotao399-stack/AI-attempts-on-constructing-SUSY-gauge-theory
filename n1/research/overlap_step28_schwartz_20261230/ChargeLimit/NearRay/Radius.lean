import ChargeLimit.NearRay.Disk

/-! The radius, regularity threshold and quadratic constant are independent of the period and the four seams. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Matrix
open ComplexLink (Patch block)
open FlatCost (Budget scaled)
open Bulk (count)
open Chart.Coordinates (vector vector_bound)
open scoped NNReal
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ} {P : Patch} {r d : ℝ}

theorem disk : Nonempty Disk := by
  obtain ⟨P⟩ := ComplexLink.exists_patch
  obtain ⟨u,hu,h⟩ := Bulk.kernel
  obtain ⟨v,hv,hv'⟩ := Bulk.real_segment
  let s := min P.radius u
  have hs : 0 < s := lt_min P.positive hu
  have hp := P.pos
  refine ⟨⟨min v (s/257),lt_min hv (by positivity),wall P,
    by unfold wall; positivity,?_,?_⟩⟩
  · intro N A ha
    exact hv' _ (ha.trans (min_le_left _ _))
  intro N cut A r ha hr
  refine ⟨zero_le_one,by norm_num,fun z hz => ?_⟩
  have hz' : ‖1+z‖ < 257 := (norm_add_le _ _).trans_lt (by rw [norm_one]; linarith only [hz])
  have hl : ‖A‖ * ‖1+z‖ < s :=
    (mul_le_mul_of_nonneg_right (ha.trans (hr.trans (min_le_right _ _)))
      (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hz' (by positivity : 0 < s/257)).trans_eq
        (by ring))
  have hm := lt_min_iff.mp hl
  have hh := h cut hm.2
  exact ⟨(diff hh).comp z (differentiableAt_id.const_add 1),
    (sharp hm.1 hh).trans (Real.exp_le_exp.mpr (price_le ha hz'.le _))⟩

end ChargeLimit.NearRay
