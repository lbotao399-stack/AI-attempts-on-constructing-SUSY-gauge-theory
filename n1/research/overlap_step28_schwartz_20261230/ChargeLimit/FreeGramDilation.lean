import ChargeLimit.FreeGramHermitian
import ChargeLimit.FreeGramPositive
import ChargeLimit.FreeGramScale
import ChargeLimit.FreeHomogeneity
import ChargeLimit.ProfileScale

/-! Positive definiteness and an explicit coercivity margin for every scale of one smooth test. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

open Physical
open scoped ComplexOrder

variable {r : ℝ}

lemma dilation (hg : Free.Probe g) (hr : 0 < r) : Free.Probe (dilate r g) := by
  refine ⟨hg.toBefore.dilation hr,fun x => ?_,fun x => ?_,?_⟩
  · rw [dilate_apply hr]; exact hg.real _
  · rw [dilate_apply hr]; exact hg.nonneg _
  obtain ⟨x,hx⟩ := hg.nonzero
  exact ⟨r • x,by rwa [dilate_at hr]⟩

local instance pair_haar : Measure.IsAddHaarMeasure (volume : Measure (Space × Space)) := by
  rw [Measure.volume_eq_prod Space Space]
  infer_instance

theorem scaling (hr : 0 < r) (g : Test) (a b : Cube.Input) :
    smear (dilate r g) a b = (r:ℂ) * smear g a b := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd : Module.finrank ℝ (Space × Space) = 8 := by simp [Module.finrank_prod,Space]
  simp only [smear,Matrix.of_apply]
  rw [Free.integral_change _ hr,hd,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [Free.weight_dilate hr,map_smul,point_scale hr]
  field_simp

theorem scale_form (hr : 0 < r) (g : Test) (v : Row) :
    form (smear (dilate r g)) v = (r:ℂ) * form (smear g) v := by
  simp only [form_eq,scaling hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem coercive (hg : Near g (1/24)) (hr : 0 < r) (v : Row) :
    r * Minor.energy v ≤ (form (smear (dilate r g)) v).re := by
  rw [scale_form hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (lower (estimate hg) v) hr.le

theorem gram_theorem (hg : Near g (1/24)) (hr : 0 < r) :
    (smear (dilate r g)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hermitian _) fun v hv => ?_
  exact Complex.lt_def.mpr ⟨(mul_pos hr (energy_pos hv)).trans_le (coercive hg hr v),
    (show (form (smear (dilate r g)) v).im = 0 from
      (hermitian _).im_star_dotProduct_mulVec_self v).symm⟩

end ChargeLimit.FreeGram
