import Paper.Haar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
namespace Paper
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Finite normalized left-invariant measure on a measurable group is inversion
invariant, including nonabelian groups. Tonelli applied to x⁻¹ y; no right
invariance, modular-function or abelian instance is assumed. -/
theorem probability_left_invariant_inv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] : Measure.IsInvInvariant μ := by
  constructor
  change Measure.map Inv.inv μ=μ
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_inv hs]
  let f : G → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hxy : Measurable (fun p : G×G => f (p.1⁻¹*p.2)) :=
    hf.comp (measurable_fst.inv.mul measurable_snd)
  have hx (x : G) : (∫⁻ y, f (x⁻¹*y) ∂μ) = ∫⁻ y, f y ∂μ :=
    (measurePreserving_mul_left μ x⁻¹).lintegral_comp hf
  have hy (y : G) : (∫⁻ x, f (x⁻¹*y) ∂μ) = ∫⁻ x, f x⁻¹ ∂μ := by
    have hfy : Measurable (fun x : G => f (x⁻¹*y)) :=
      hf.comp (measurable_inv.mul measurable_const)
    have hh := (measurePreserving_mul_left μ y).lintegral_comp hfy
    change (∫⁻ z, f ((y*z)⁻¹*y) ∂μ) = ∫⁻ x, f (x⁻¹*y) ∂μ at hh
    simpa [mul_inv_rev,mul_assoc] using hh.symm
  have hswap := lintegral_lintegral_swap (μ:=μ) (ν:=μ)
      (f:=fun x y => f (x⁻¹*y)) hxy.aemeasurable
  have hinv : (∫⁻ y, f y ∂μ) = ∫⁻ x, f x⁻¹ ∂μ := by
    calc
      _ = ∫⁻ x, ∫⁻ y, f (x⁻¹*y) ∂μ ∂μ := by simp_rw [hx]; simp
      _ = ∫⁻ y, ∫⁻ x, f (x⁻¹*y) ∂μ ∂μ := hswap
      _ = _ := by simp_rw [hy]; simp
  have h1 : (∫⁻ x, f x ∂μ)=μ s := by simp [f,lintegral_indicator_const hs]
  have h2 : (∫⁻ x, f x⁻¹ ∂μ)=μ (Inv.inv ⁻¹' s) := by
    simpa [f] using (lintegral_indicator_const_comp (μ:=μ) (f:=Inv.inv) measurable_inv hs 1)
  rw [← h2, ← h1,hinv]

/-- Actual author's compact normalized SU(2) Haar measure, not an abstract
assumption of inversion invariance in the gauge reflection. -/
theorem actual_haar_invInvariant : Measure.IsInvInvariant haar :=
  probability_left_invariant_inv haar

#print axioms probability_left_invariant_inv
#print axioms actual_haar_invInvariant
end
end Paper
