import XuGap.ChartDensity

/-!
# Formal adjoints and spacelike locality of physical test operators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}


theorem MultipletChart.test_back (v : V) (hf : HasCompactSupport f.val) :
    ∃ A, CoreAdjoint (C.onHooks v f) A := by
  rw [C.onHooks_sample v hf]
  exact ⟨_,CoreAdjoint.add
    (show CoreAdjoint _ _ from (Z.fields.smear (C.label false v) (realSpaceTest f hf)).formal)
    (show CoreAdjoint _ _ from (Z.fields.smear (C.label true v) (realSpaceTest f hf)).formal)⟩

theorem MultipletChart.test_back_neg (v : V) (hf : HasCompactSupport f.val) :
    ∃ A, CoreAdjoint (-(C.onHooks v f)) A := by
  obtain ⟨A,h⟩ := C.test_back v hf
  refine ⟨-A,fun u w => ?_⟩
  rw [LinearMap.neg_apply,LinearMap.neg_apply,inner_neg_left,inner_neg_right,h]

theorem realSpaceTest_support (hf : HasCompactSupport f.val) :
    tsupport (realSpaceTest f hf) ⊆ tsupport f.val := by
  apply closure_mono
  intro x hx he
  apply hx
  change (f.val x:ℂ) = 0
  rw [he,Complex.ofReal_zero]

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} (P : PointParity R)

include P in
theorem PointParity.test_local (hv : SingleParity F false v) :
    Z.fields.densityLocal (C.onHooks v) := by
  intro i g hg t ht he
  have hz (k : τ) : F.smear k true v = 0 := hv k
  rw [C.onHooks_sample v ht,← C.sample _ (realSpaceTest_compact t ht) true,
    hz,hz,smul_zero,add_zero,add_zero]
  have h := Z.fields.localPair (C.label false v) i _ _ (realSpaceTest_compact t ht) hg
    (fun a ha b hb => he a (realSpaceTest_support ht ha) b hb)
  rw [P.label] at h
  exact h

#print axioms XuGap.MultipletChart.test_back
#print axioms XuGap.MultipletChart.test_back_neg
#print axioms XuGap.realSpaceTest_support
#print axioms XuGap.PointParity.test_local

end XuGap
