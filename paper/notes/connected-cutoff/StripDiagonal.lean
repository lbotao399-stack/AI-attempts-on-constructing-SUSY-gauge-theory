import StripFrozen
import StripFold

/-! # Massive normalization of the diagonal conditional massless insertion -/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section

variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (cut : Lattice N) (O : GaugeField (N*2) → Grassmann N)

def stripDiagonal (w : SU2 → ℝ) (m : ℝ) (U : GaugeField (N*2)) : ℂ :=
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let μ := spliceLaw β U (frozenHalf U j) w
  baseMoment cut μ O / (massPartition cut μ m : ℂ)

include hw in
private theorem frozen_integral_measurable (j : ℕ) (f : GaugeField (N*2) → ℂ)
    (h : Measurable (fun V => (wilsonWeight β w V:ℂ) * f V)) :
    Measurable (fun U => ∫ V, f V ∂spliceLaw β U (frozenHalf U j) w) := by
  let μ := gaugeMeasure (N*2)
  have he (U : GaugeField (N*2)) :
      (∫ V, f V ∂spliceLaw β U (frozenHalf U j) w) =
        ∫ z, (wilsonWeight β w (frozenPair j U z) : ℂ) * f (frozenPair j U z) ∂μ.prod μ := by
    rw [spliceLaw_integral β hw,frozenHalf_splice]
    have hU : Measurable (frozenPair j U) :=
      (frozenPair_measurable (N:=N) j).comp (f:=fun x => (U,x)) (measurable_const.prodMk measurable_id)
    exact integral_map hU.aemeasurable h.aestronglyMeasurable
  simp_rw [he]
  exact ((h.comp (frozenPair_measurable (N:=N) j)).stronglyMeasurable.integral_prod_right'
    (ν:=μ.prod μ)).measurable

include hw in
theorem stripDiagonal_measurable (ht : Tame O) {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    Measurable (stripDiagonal β cut O w m) := by
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let W := wilsonFamily N β hw
  have ha : Measurable (fun V => (wilsonWeight β w V:ℂ) *
      amplitude cut (fermionLinks V) (O V)) := by
    have h : (fun V => (wilsonWeight β w V:ℂ) * amplitude cut (fermionLinks V) (O V)) =
        fun V => integrand cut W O V / massIntegral N := by
      funext V
      apply (eq_div_iff mass_ne).mpr
      rw [mul_assoc]
      by_cases hV : wilsonWeight β w V = 0
      · have hz : W.density V = 0 := hV
        simp [integrand,hV,hz]
      rw [physical_reading cut _ (W.regular V hV)]
      rfl
    rw [h]
    exact (tame_scalar (integrand_tame cut W ht)).1.div_const _
  have hg : ContinuousOn (fun V : GaugeField (N*2) => gluinoIntegral cut (fermionLinks V) m 0)
      {V | Regular (fermionLinks V)} :=
    (integral_continuous cut m 0).comp links_continuous.continuousOn fun _ hV => hV
  have hm' : Measurable (fun V => (wilsonWeight β w V:ℂ) *
      gluinoIntegral cut (fermionLinks V) m 0) := by
    have ht' := (Complex.continuous_ofReal.comp W.continuous).measurable.mul (mask_measurable hg).1
    convert ht' using 1
    funext V
    symm
    simp only [Pi.mul_apply,Function.comp_apply]
    by_cases hV : W.density V = 0
    · change (W.density V:ℂ) * _ = (W.density V:ℂ) * _
      simp only [hV,Complex.ofReal_zero,zero_mul]
    rw [Set.indicator_of_mem (show V ∈ {V | Regular (fermionLinks V)} from W.regular V hV)]
    rfl
  have hv (U : GaugeField (N*2)) :
      (massPartition cut (spliceLaw β U (frozenHalf U j) w) m : ℂ) =
        ∫ V, gluinoIntegral cut (fermionLinks V) m 0 ∂spliceLaw β U (frozenHalf U j) w :=
    mass_partition_value cut (spliceLaw_regular β hw U _) hm hm1
  change Measurable (fun U => baseMoment cut (spliceLaw β U (frozenHalf U j) w) O /
    (massPartition cut (spliceLaw β U (frozenHalf U j) w) m : ℂ))
  simp_rw [hv]
  exact (frozen_integral_measurable β hw j _ ha).div (frozen_integral_measurable β hw j _ hm')

end
end Paper.Reflection
