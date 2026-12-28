import XuGap.LocalTransport
import XuGap.KernelDivision
import XuGap.ApartRegions

/-!
# Compact physical smears on the translation orbit of the point field
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap ContDiff ENat
namespace XuGap

variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  {R : UnitResolution H} (X : ContinuumSector S L ι)

open Real in
theorem CompactTransfer.physical_smear (g : CompactTransfer) {τ : ℝ} (ht : 0 < τ) :
    ∃ f : SpaceTest, HasCompactSupport ⇑f ∧
      ∀ (x : Momentum) (A : Momentum → ℂ),
        (∫ y, f y * A (x+y)) = spaceSmear g.f A τ x := by
  let r := -(2*π)*τ⁻¹
  have hr : r ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  let c := |(r^4)⁻¹|
  have hc : c ≠ 0 := abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hr))
  let p : Momentum → ℂ := fun y => c • g.f (r⁻¹ • y)
  have hd : ContDiff ℝ ∞ p :=
    contDiff_const.smul (g.smooth.comp (contDiff_const.smul contDiff_id))
  have hp : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact
      (g.compact.image (show Continuous (fun u : Momentum => r • u) from
        continuous_const.smul continuous_id))
    intro y hy
    refine ⟨r⁻¹ • y,subset_closure ?_,smul_inv_smul₀ hr y⟩
    change g.f _ ≠ 0
    intro h
    exact hy (by change c • g.f _ = 0; rw [h,smul_zero])
  refine ⟨compactSchwartz hd hp,hp,fun x A => ?_⟩
  change (∫ y, p y * A (x+y)) = _
  have a := (volume : Measure Momentum).integral_comp_smul (fun y => p y * A (x+y)) r
  rw [show Module.finrank ℝ Momentum = 4 by simp [Momentum,finrank_euclideanSpace]] at a
  apply smul_right_injective ℂ hc
  refine a.symm.trans ?_
  change _ = c • spaceSmear g.f A τ x
  rw [spaceSmear,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [show shellShift τ y = r • y from shellShift_apply _ _]
  simp only [p,inv_smul_smul₀ hr,smul_mul_assoc]

theorem apart_translated_test {x : Momentum} {K W : Set Momentum}
    (hk : IsCompact K) (hw : IsCompact W) :
    ∀ᶠ j : ℕ in atTop, apart (translated (spaceRay j+x) K) W := by
  filter_upwards [apart_ray zero_lt_one (translated_compact x hk) hw] with j hj
  intro y hy v hv
  have ha : y-spaceRay j ∈ translated x K := by
    change y-spaceRay j-x ∈ K
    rw [sub_sub]
    exact hy
  have b := hj _ ha
  rw [one_smul,add_sub_cancel] at b
  exact b y (mem_closedBall_self (by norm_num)) v hv

#print axioms XuGap.CompactTransfer.physical_smear
#print axioms XuGap.apart_translated_test

end XuGap
