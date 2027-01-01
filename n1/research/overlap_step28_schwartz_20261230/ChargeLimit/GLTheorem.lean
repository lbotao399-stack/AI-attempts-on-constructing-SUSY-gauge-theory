import ChargeLimit.GLExpansion

/-! The whole Brillouin cube at mass one over L. A finite subtraction constant, inverse scale convergence and fixed-ratio running. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

theorem expansion (e : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
    |reference i j L - (-11/(3*Real.pi^2)*Real.log L + finitePart i j)| ≤ C/L := by
  obtain ⟨K,hK⟩ := estimates i j
  have hh := hK.pos
  have hm := size_nn
  have hv := volume_pos
  refine ⟨3*K*size/zoneVolume+1,by positivity,fun L hL => ?_⟩
  exact (expansion_bound e hK hL).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hL))

theorem subtracted_limit (e : i ≠ j) :
    Tendsto (fun L => reference i j L - beta * Real.log L)
      atTop (𝓝 (finitePart i j)) := by
  obtain ⟨C,_,h⟩ := expansion e
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds (x:=C) |>.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  rw [Real.norm_eq_abs,sub_sub]
  exact h L hL

theorem fixed_ratio (e : i ≠ j) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L => reference i j (a*L) - reference i j L)
      atTop (𝓝 (-11/(3*Real.pi^2)*Real.log a)) := by
  have ht := subtracted_limit e
  have hd := (ht.comp (tendsto_id.const_mul_atTop ha)).sub ht
  have hs := hd.add (tendsto_const_nhds (x:=beta * Real.log a))
  rw [sub_self,zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change reference i j (a*L) - beta * Real.log (a*L) -
    (reference i j L - beta * Real.log L) + beta * Real.log a = _
  rw [Real.log_mul ha.ne' hL.ne']
  ring

end ChargeLimit.VectorLoop
