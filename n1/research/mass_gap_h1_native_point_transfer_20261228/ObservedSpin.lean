import D4Bridge.PointCenter

/-! Construct the spin multiplet and its two statistics laws on the original chart. Only the linear spinor current and the quartic are tested for covariance. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
    (d : B.chargeLaw) (cen : gradedCenter B)
    (ax : C.axialCovariance B) (base : R (dottedQuartic (spinUnit 0)) = F.Bstar)
    (qu : C.quarticCovariance B R)
def observedSpin : SpinMultiplet C B R where
  act := pointAction par det cover
  point := image_action par det cover
  axial g x := action_image par det cover (ax g x)
  left := action_left par det cover d
  right := action_right par det cover d
  base := base
  quartic g x := action_image par det cover (qu g x)
  current_even i j := ⟨fun t => by simp [F.hJ],fun f hf => par false f hf (F.J i j)⟩
  tensor_even x := center_even par det cover cen (center_four par det cover qu x)

theorem observed_even : (observedSpin par det cover d cen ax base qu).statistics :=
  fun _ h => center_even par det cover cen h

theorem observed_odd : (observedSpin par det cover d cen ax base qu).oddStatistics :=
  fun _ h => center_odd par det cover cen h

theorem observed_scalar {s : V} (sc : ∀ g, C.contravariant g s s) (g : Λ) :
    (observedSpin par det cover d cen ax base qu).act g s = s :=
  action_image par det cover (sc g)

#print axioms XuGap.NativeSchwartz.observedSpin
#print axioms XuGap.NativeSchwartz.observed_even
#print axioms XuGap.NativeSchwartz.observed_odd
#print axioms XuGap.NativeSchwartz.observed_scalar
end XuGap.NativeSchwartz
