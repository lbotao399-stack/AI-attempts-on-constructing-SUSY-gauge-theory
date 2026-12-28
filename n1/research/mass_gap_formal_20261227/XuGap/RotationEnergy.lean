import XuGap.MultipletLine

/-!
# A unit spin frame fixes the time coordinate and the Euclidean norm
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

theorem spinPair_time (u : WeylPair) (hu : spinRay u 0 = 1) (k : Momentum) :
    ⟪k,spinRay u⟫_ℝ + ⟪k,spinRay (spinPartner u)⟫_ℝ = 2*k 0 := by
  rw [← inner_add_right]
  have h : spinRay u + spinRay (spinPartner u) = jointVector (2,0) := by
    ext i
    rw [PiLp.add_apply]
    fin_cases i
    · change spinRay u 0 + spinRay (spinPartner u) 0 = 2
      rw [hu,spinPartner_unit hu]
      norm_num
    · change spinRay u 1 + spinRay (spinPartner u) 1 = 0
      simp [spinRay,spinPartner]
      ring
    · change spinRay u 2 + spinRay (spinPartner u) 2 = 0
      simp [spinRay,spinPartner]
      ring
    change spinRay u 3 + spinRay (spinPartner u) 3 = 0
    simp [spinRay,spinPartner]
  rw [h,jointVector_pair,inner_zero_right,add_zero,mul_comm]
  rfl

theorem spinPartner_unit_zero : spinPartner (spinUnit 0) = spinUnit 1 := by
  ext i
  fin_cases i <;> simp [spinPartner,spinUnit,Pi.single_apply]

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {g : Λ} {u : WeylPair}
    (hu : spinRay u 0 = 1)
    (h : B.matrix g u = spinUnit 0) (k : B.matrix g (spinPartner u) = spinUnit 1)

include hu h k in
theorem SpinKinematics.axes_time (w : Momentum) :
    Z.action.onMomenta g w 0 = w 0 := by
  have e (v : WeylPair) :
      ⟪Z.action.onMomenta g w,spinRay (B.matrix g v)⟫_ℝ = ⟪w,spinRay v⟫_ℝ := by
    rw [← B.position_ray,real_inner_comm,Z.action.exact_dual,real_inner_comm]
  have a := spinPair_time _ (spinUnit_time 0) (Z.action.onMomenta g w)
  rw [spinPartner_unit_zero,← h,← k,e,e,spinPair_time u hu] at a
  linarith

omit [CompleteSpace H] [MeasurableSpace Λ] in
theorem LorentzAction.fixed_norm (A : LorentzAction J Λ) (g : Λ)
    (t : ∀ k, A.onMomenta g k 0 = k 0) (w : Momentum) :
    ‖A.onMomenta g w‖ = ‖w‖ := by
  have a : (A.onMomenta g w 0)^2 - ‖(splitPosition (A.onMomenta g w)).2‖^2 =
      (w 0)^2 - ‖(splitPosition w).2‖^2 := by
    change (A.momentum g (splitPosition w)).1^2 -
      ‖(splitPosition (jointVector (A.momentum g (splitPosition w)))).2‖^2 = _
    rw [split_joint]
    exact A.mass g _
  rw [t] at a
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [split_square,split_square,t]
  linarith

#print axioms XuGap.spinPair_time
#print axioms XuGap.spinPartner_unit_zero
#print axioms XuGap.SpinKinematics.axes_time
#print axioms XuGap.LorentzAction.fixed_norm

end XuGap
