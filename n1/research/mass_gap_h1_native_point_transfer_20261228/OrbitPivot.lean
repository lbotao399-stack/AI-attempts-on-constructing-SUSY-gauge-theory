import D4Bridge.OrbitProducts

/-! Two charts and finite products control the whole spin orbit from the upper family alone. -/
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
variable {A : Λ →* Module.End ℂ V}

variable (h : finiteFamily A (upperLift B))

include h in
theorem finite_lower_family : finiteFamily A (lowerLift B) :=
  finite_family_mul
    (finite_family_mul (finite_family_const _ _) (finite_family_comp h (fun z => -z)))
    (finite_family_const _ _)

include h in
theorem finite_diagonal_family : finiteFamily A (rootDiagonal B) :=
  finite_family_mul (finite_family_mul (finite_family_mul h
    (finite_family_comp (finite_lower_family h) (fun z => -z⁻¹))) h) (finite_family_const _ _)

include h in
theorem finite_pivot_family (a b c : Λ → ℂ) :
    finiteFamily A (fun g => pivotProduct B (a g) (b g) (c g)) :=
  finite_family_mul (finite_family_mul
    (finite_family_comp (finite_lower_family h) (fun g => c g / a g))
    (finite_family_comp (finite_diagonal_family h) a))
    (finite_family_comp h (fun g => b g / a g))

include h in
theorem finite_full_orbit (fact : spinFactors B A) : finiteSpinOrbits A := by
  intro v
  let a (g : Λ) := B.matrix g (spinUnit 0) 0
  let b (g : Λ) := B.matrix g (spinUnit 1) 0
  let c (g : Λ) := B.matrix g (spinUnit 0) 1
  obtain ⟨P,d,r⟩ := finite_pivot_family h a b c v
  have q (g : Λ) (hg : a g ≠ 0) : A g v ∈ P := by
    have eq : B.matrix (pivotProduct B (a g) (b g) (c g)) = B.matrix g :=
      pivot_matrix B g rfl rfl rfl hg
    rw [← fact _ _ eq]
    exact r g
  apply generated_orbit A v (P ⊔ P.map (A (weylLift B)))
  intro g
  by_cases hg : a g = 0
  · have k : a ((weylLift B)⁻¹*g) ≠ 0 := by
      unfold a
      rw [move_pivot_second]
      intro e
      have eq := B.proper g
      unfold a at hg
      simp [unitSpin,hg,e] at eq
    apply Submodule.mem_sup_right
    refine ⟨_,q _ k,?_⟩
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]
  exact Submodule.mem_sup_left (q g hg)

#print axioms XuGap.NativeSchwartz.finite_lower_family
#print axioms XuGap.NativeSchwartz.finite_diagonal_family
#print axioms XuGap.NativeSchwartz.finite_pivot_family
#print axioms XuGap.NativeSchwartz.finite_full_orbit
end XuGap.NativeSchwartz
