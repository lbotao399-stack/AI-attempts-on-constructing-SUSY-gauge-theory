import D4Bridge.PointCharges
import XuGap.DottedOddBound

/-! Read the two parity sectors using the physical central element. Quartic parity is tested on its five spanning columns. -/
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
def gradedCenter (B : SpinKinematics Z.action) : Prop :=
  ∀ i : J.resolution.smooth, Z.action.transform B.central i = Z.fields.grade.core i

variable (cen : gradedCenter B)

include cen in
theorem center_even {v : V} (e : pointAction par det cover B.central v = v) :
    C.HasParity false v := by
  apply point_even par det
  intro a b
  have h := image_action par det cover B.central v a b
  rwa [cen,cen,e] at h

include cen in
theorem center_odd {v : V} (e : pointAction par det cover B.central v = -v) :
    C.HasParity true v := by
  apply point_odd par det
  intro a b
  have h := image_action par det cover B.central v a b
  rw [cen,cen,e] at h
  exact h.trans (map_neg (C.formAt _ _) v)

theorem center_four (law : C.quarticCovariance B R) (X : SpinSlots 1 5) :
    pointAction par det cover B.central (R X) = R X := by
  have e (u : WeylPair) : pointAction par det cover B.central (R (dottedQuartic u)) =
      R (dottedQuartic u) := by
    rw [action_image par det cover (law B.central u),B.central_matrix]
    have d : (-1 : Module.End ℂ WeylPair) u = (-1:ℂ) • u := by simp
    rw [d,dottedQuartic_scale]
    norm_num
  obtain ⟨s,_,h⟩ := extremal_finite 1 5 isOpen_univ univ_nonempty
  obtain ⟨c,r⟩ := h X
  have k (u : ℂ) : pointAction par det cover B.central (R (extremal 1 5 u)) =
      R (extremal 1 5 u) := by rw [← dottedQuartic_line,e]
  rw [← r]
  simp only [map_sum,map_smul,k]

#print axioms XuGap.NativeSchwartz.gradedCenter
#print axioms XuGap.NativeSchwartz.center_even
#print axioms XuGap.NativeSchwartz.center_odd
#print axioms XuGap.NativeSchwartz.center_four
end XuGap.NativeSchwartz
