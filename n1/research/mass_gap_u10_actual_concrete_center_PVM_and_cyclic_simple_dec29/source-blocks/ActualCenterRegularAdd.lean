import Mathlib.MeasureTheory.Measure.Regular
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace XuGap
variable {X:Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
 (μ ν:Measure X) [Measure.Regular μ] [Measure.Regular ν] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
omit [BorelSpace X] in
theorem actualCenterRegularAdd : (μ+ν).Regular := by
  refine { toIsFiniteMeasureOnCompacts := inferInstance, toOuterRegular := ?_, innerRegular := ?_ }
  · refine ⟨?_⟩
    intro A hA r hr
    rw [Measure.add_apply] at hr
    obtain ⟨δ,hδ0,hδ⟩:=ENNReal.lt_iff_exists_add_pos_lt.1 hr
    let e:NNReal:=δ/2
    have he:0 < e:=by dsimp [e];positivity
    have hEE:(e:ℝ≥0∞)+(e:ℝ≥0∞)=(δ:ℝ≥0∞):=by
      rw [←ENNReal.coe_add]
      congr 1
      apply Subtype.ext
      change ((δ:ℝ)/2+(δ:ℝ)/2)=(δ:ℝ)
      ring
    obtain ⟨U,hUA,hU,hμU⟩:=Measure.OuterRegular.outerRegular (μ:=μ) hA (μ A+e)
      (ENNReal.lt_add_right (measure_ne_top μ A) (by exact_mod_cast he.ne'))
    obtain ⟨V,hVA,hV,hνV⟩:=Measure.OuterRegular.outerRegular (μ:=ν) hA (ν A+e)
      (ENNReal.lt_add_right (measure_ne_top ν A) (by exact_mod_cast he.ne'))
    refine ⟨U∩V,subset_inter hUA hVA,hU.inter hV,?_⟩
    rw [Measure.add_apply]
    calc
      μ (U∩V)+ν (U∩V)≤μ U+ν V:=add_le_add (measure_mono inter_subset_left) (measure_mono inter_subset_right)
      _≤(μ A+e)+(ν A+e):=add_le_add hμU.le hνV.le
      _=μ A+ν A+δ:=by rw [←hEE]; simp only [add_assoc,add_left_comm,add_comm]
      _<r:=hδ
  · intro U hU r hr
    rw [Measure.add_apply] at hr
    obtain ⟨δ,hδ0,hδ⟩:=ENNReal.lt_iff_exists_add_pos_lt.1 hr
    let e:NNReal:=δ/2
    have he:0 < e:=by dsimp [e];positivity
    have hEE:(e:ℝ≥0∞)+(e:ℝ≥0∞)=(δ:ℝ≥0∞):=by
      rw [←ENNReal.coe_add]
      congr 1
      apply Subtype.ext
      change ((δ:ℝ)/2+(δ:ℝ)/2)=(δ:ℝ)
      ring
    obtain ⟨K,hKU,hK,hμK⟩:=(Measure.Regular.innerRegular (μ:=μ)).exists_subset_lt_add (ε:=(e:ENNReal)) isCompact_empty hU (measure_ne_top μ U) (by exact_mod_cast he.ne')
    obtain ⟨L,hLU,hL,hνL⟩:=(Measure.Regular.innerRegular (μ:=ν)).exists_subset_lt_add (ε:=(e:ENNReal)) isCompact_empty hU (measure_ne_top ν U) (by exact_mod_cast he.ne')
    refine ⟨K∪L,union_subset hKU hLU,hK.union hL,?_⟩
    rw [Measure.add_apply]
    apply (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1
    calc
      r+(δ:ℝ≥0∞) < μ U+ν U:=hδ
      _≤(μ K+e)+(ν L+e):=add_le_add hμK.le hνL.le
      _≤(μ (K∪L)+e)+(ν (K∪L)+e):=add_le_add
        (add_le_add_right (measure_mono subset_union_left) _) (add_le_add_right (measure_mono subset_union_right) _)
      _=μ (K∪L)+ν (K∪L)+δ:=by rw [←hEE]; simp only [add_assoc,add_left_comm,add_comm]
#print axioms XuGap.actualCenterRegularAdd
end XuGap
