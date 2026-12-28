import XuGap.AxisIsometry

/-!
# A transverse laboratory displacement rotates into the fixed plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

theorem spinUnit_pair_zero (w : Momentum) :
    ⟪w,spinRay (spinUnit 0)⟫_ℝ = w 0 + w 3 := by
  apply Complex.ofReal_injective
  rw [spinRay_pair]
  simp [spinSymbol,spinUnit,Pi.single_apply]

theorem spaceVector_spatial {w : Momentum} (h : w 0 = 0) :
    spaceVector (spatialPart w) = w := by
  ext i
  cases i using Fin.cases
  · exact h.symm
  rfl

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {g : Λ} {u : WeylPair}
    (hu : spinRay u 0 = 1)
    (h : B.matrix g u = spinUnit 0) (k : B.matrix g (spinPartner u) = spinUnit 1)

theorem SpinKinematics.to_pole (B : SpinKinematics Z.action) (hu : spinRay u 0 = 1) :
    ∃ g, B.matrix g u = spinUnit 0 ∧ B.matrix g (spinPartner u) = spinUnit 1 := by
  obtain ⟨g,a,b⟩ := B.columns hu
  refine ⟨g⁻¹,?_,?_⟩
  · rw [← a,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  rw [← b,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

include hu h k in
theorem SpinKinematics.to_plane {x : Spatial} (p : ⟪spaceVector x,spinRay u⟫_ℝ = 0) :
    (Z.action.position g (spaceVector x)) 0 = 0 ∧
    (Z.action.position g (spaceVector x)) 3 = 0 := by
  let t := SpinKinematics.axes_time hu h k
  have e : Z.action.position g (spaceVector x) 0 = 0 := by
    rw [Z.action.fixed_position g t]
    exact t (spaceVector x)
  have d := Z.action.exact_dual g (spinRay u) (spaceVector x)
  rw [B.position_ray,h,real_inner_comm,spinUnit_pair_zero,real_inner_comm (spaceVector x),p] at d
  rw [Z.action.fixed_position g t] at e ⊢
  change Z.action.onMomenta g (spaceVector x) 0 = 0 at e
  rw [e,zero_add] at d
  exact ⟨e,d⟩

#print axioms XuGap.spinUnit_pair_zero
#print axioms XuGap.spaceVector_spatial
#print axioms XuGap.SpinKinematics.to_pole
#print axioms XuGap.SpinKinematics.to_plane

end XuGap
