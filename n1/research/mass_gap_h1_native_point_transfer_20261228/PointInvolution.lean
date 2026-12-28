import D4Bridge.PointAction

/-! Construct the grading of the abstract field vectors by subtraction of the two measured parts and uniqueness at the origin. -/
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

variable (par : testParity C) (det : slotDetection C) (cover : pointLabels C)

include par cover in
theorem sign_exists (v : V) :
    ∃ u, ∀ a b, C.point u a b = C.point v (Z.fields.grade.core a) (Z.fields.grade.core b) := by
  obtain ⟨r,hr⟩ := cover (C.label false v)
  obtain ⟨s,hs⟩ := cover (C.label true v)
  refine ⟨r-s,fun a b => ?_⟩
  rw [point_grade par]
  change C.formAt a b (r-s) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (hr a b) (hs a b)

def pointSign : Module.End ℂ V where
  toFun v := (sign_exists par cover v).choose
  map_add' := by
    intro v w
    apply point_ext par det
    intro a b
    rw [(sign_exists par cover (v+w)).choose_spec, C.point_add,C.point_add,
        (sign_exists par cover v).choose_spec,(sign_exists par cover w).choose_spec]
  map_smul' := by
    intro z v
    apply point_ext par det
    intro a b
    change C.point _ a b = C.point (z • (sign_exists par cover v).choose) a b
    rw [(sign_exists par cover (z • v)).choose_spec, C.point_scale,C.point_scale,
        (sign_exists par cover v).choose_spec]

theorem point_sign (v : V) (a b : J.resolution.smooth) :
    C.point (pointSign par det cover v) a b =
    C.point v (Z.fields.grade.core a) (Z.fields.grade.core b) :=
  (sign_exists par cover v).choose_spec a b

#print axioms XuGap.NativeSchwartz.sign_exists
#print axioms XuGap.NativeSchwartz.pointSign
#print axioms XuGap.NativeSchwartz.point_sign
end XuGap.NativeSchwartz
