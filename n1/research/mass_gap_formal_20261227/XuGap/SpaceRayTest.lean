import XuGap.KernelDivision
import XuGap.LocalTransport
import XuGap.CenteredLocal

/-!
# Compact tests after the Fourier change of units

The real scale includes the minus sign and the factor of two pi.
Use its absolute Jacobian before translating the resulting smear.
-/
noncomputable section
open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace ContDiff ENat
namespace XuGap

theorem CompactTransfer.local_test (g : CompactTransfer) {τ : ℝ} (ht : 0 < τ) :
    ∃ f : SpaceTest, HasCompactSupport ⇑f ∧ ∀ (x : Momentum) (A : Momentum → ℂ),
      (∫ y, f y * A (x+y)) = spaceSmear g.f A τ x := by
  let c := -(2*π)*τ⁻¹
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (inv_ne_zero ht.ne')
  let d := |((c⁻¹) ^ Module.finrank ℝ Momentum)⁻¹|
  have hd : d ≠ 0 := abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (inv_ne_zero hc)))
  let p (y : Momentum) := d⁻¹ • g.f (c⁻¹ • y)
  have h : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact
      (g.compact.image (show Continuous (fun y : Momentum => c • y) from
        continuous_const.smul continuous_id))
    intro y hy
    refine ⟨c⁻¹ • y,subset_tsupport _ ?_,smul_inv_smul₀ hc _⟩
    intro hn
    exact hy (by simp [p,hn])
  have s : ContDiff ℝ ∞ p := contDiff_const.smul
    (g.smooth.comp (contDiff_const.smul contDiff_id))
  refine ⟨compactSchwartz s h,h,fun x A => ?_⟩
  let B (z : Momentum) := g.f z * A (x + shellShift τ z)
  have e (y : Momentum) : p y * A (x+y) = d⁻¹ • B (c⁻¹ • y) := by
    unfold p B
    rw [smul_mul_assoc,show shellShift τ (c⁻¹ • y) = y by
      rw [shellShift_apply]; exact smul_inv_smul₀ hc y]
  change (∫ y, p y * A (x+y)) = ∫ z, B z
  simp_rw [e]
  rw [integral_smul,(volume : Measure Momentum).integral_comp_smul B c⁻¹]
  exact inv_smul_smul₀ hd _

#print axioms XuGap.CompactTransfer.local_test

end XuGap
