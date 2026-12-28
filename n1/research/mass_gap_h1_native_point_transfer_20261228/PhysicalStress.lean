import D4Bridge.TestedIdentity

/-! Keep only the ordinary translation normalization at this stage.
All other stress-system laws follow from the chart and its test parity. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ContDiff Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

def ordinaryStress (κ : ℝ) : Prop :=
  ∀ a (g : SpaceTest), HasCompactSupport (⇑g : Momentum → ℂ) → ∀ᶠ r in atTop,
    ∀ (h : ℝ → ℝ) (φ : Spatial → ℝ), ContDiff ℝ ∞ h → ContDiff ℝ ∞ φ →
      (∀ t, r < |t| → h t = 0) → (∫ t, h t) = 1 →
      (∀ y, ‖y‖ ≤ 2*r → φ y = 1) → (∀ y, 3*r ≤ ‖y‖ → φ y = 0) →
      ∀ f : HookFn, (∀ x, f.val x = φ (spatialPart x) * h (timePart x)) →
      ∀ j, Commute (stressForm C κ j 0 f - Z.fields.raisedP j) (Z.fields.smear a g).act

def physicalStress (par : testParity C) (κ : ℝ) (charge : ordinaryStress C κ) :
    StressSystem Z.fields (stressLabel C κ) where
  T := stressForm C κ
  J := axialForm C
  c := D1.coeff true κ
  conserve := stress_conserve C κ
  localT := measured_local C par κ
  localJ := axial_local C par
  exchange := axial_exchange C
  last := axial_last C
  identity := measured_identity C κ
  ordinary := charge

#print axioms XuGap.NativeSchwartz.ordinaryStress
#print axioms XuGap.NativeSchwartz.physicalStress
end XuGap.NativeSchwartz
