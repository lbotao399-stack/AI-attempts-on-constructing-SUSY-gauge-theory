import D4Bridge.FifthTest
import D4Bridge.RawBlocks
import XuGap.ActualNativeEq15ScaledRead
import XuGap.ActualOriginalLocalPair
import XuGap.MeasureOrbit

/-! The normalized test and the fourth-power volume profile give
identical actions before taking any limit. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

theorem fifth_profile {E : ℝ} (he : 0 < E) (f : SpaceTest) (x : Momentum) :
    fifthTest he f x = (↑(E^(-(5:ℝ))) : ℂ) * actualScaleProfile E f x := by
  rw [fifth_apply,actualScaleProfile_apply E he,Real.rpow_neg he.le,
    show E^(5:ℝ) = E^(5:ℕ) by norm_cast]
  rw [Complex.real_smul]
  push_cast
  have hn : (E:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp

omit [CompleteSpace H] in
theorem pair_back_unique {h : ∀ i, 0 ≤ e i} (P Q : OriginalLocalPair S e h)
    (eq : P.F = Q.F) : P.G = Q.G := by
  funext i
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪(u:H),(P.G i v:H)⟫_ℂ = ⟪(u:H),(Q.G i v:H)⟫_ℂ
  rw [← P.formal,← Q.formal,eq]

end XuGap.NativeSchwartz
