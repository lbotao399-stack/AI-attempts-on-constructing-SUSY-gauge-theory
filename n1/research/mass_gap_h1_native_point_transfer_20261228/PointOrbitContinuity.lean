import D4Bridge.ActionGraph
import D4Bridge.ShearQuotient
import D4Bridge.FiniteShears

/-! Read the transformed fields in the product of all two-vector tests. Continuity on the shear parameter follows by descent. -/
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
variable [IsTopologicalGroup Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)

include par det cover in
omit [MeasurableSpace Λ] in
theorem field_read_continuous (v : V) :
    Continuous fun g => pointTests C (pointAction par det cover g v) := by
  apply continuous_pi
  rintro ⟨x,y⟩
  have r (g : Λ) : pointTests C (pointAction par det cover g v) (x,y) =
      C.point v (Z.action.transform g⁻¹ x) (Z.action.transform g⁻¹ y) := by
    have u := image_action par det cover g v (Z.action.transform g⁻¹ x) (Z.action.transform g⁻¹ y)
    rw [Z.action.transform_inv,Z.action.transform_inv] at u
    exact u.symm
  simp_rw [r]
  exact ((transformed_continuous Z.action (Z.fields.form (C.label false v)) x y).add
    (transformed_continuous Z.action (Z.fields.form (C.label true v)) x y)).comp continuous_inv

include par det cover in
theorem upper_read_continuous [BorelSpace Λ] (fact : spinFactors B (pointAction par det cover)) (v : V) :
    Continuous fun z => pointTests C (pointAction par det cover (upperLift B z) v) := by
  apply (param_quotient B).continuous_iff.mpr
  have r (x : shearGroup B) : pointAction par det cover (upperLift B (shearParam B x)) =
      pointAction par det cover x := fact _ _ ((upper_matrix _ _).trans (param_matrix B x).symm)
  simp only [Function.comp_def,r]
  exact (field_read_continuous par det cover v).comp continuous_subtype_val

#print axioms XuGap.NativeSchwartz.field_read_continuous
#print axioms XuGap.NativeSchwartz.upper_read_continuous
end XuGap.NativeSchwartz
