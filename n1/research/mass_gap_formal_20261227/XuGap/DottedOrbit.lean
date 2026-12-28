import XuGap.LeftCartan

/-!
# The rotated primitive has only dotted dependence on the diagonal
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

/-- No topology is placed on the space of all point fields. -/
def SpinMultiplet.dottedOrbit (v : V) : Prop :=
  ∀ L : V →ₗ[ℂ] ℂ, DifferentiableAt ℂ (fun z => L (A.act (B.diagonalLift (conj z)) v)) 0

theorem SpinMultiplet.dottedOrbit.add {v w : V}
    (a : A.dottedOrbit v) (b : A.dottedOrbit w) : A.dottedOrbit (v+w) := by
  intro L
  simp only [map_add]
  exact (a L).add (b L)

theorem SpinMultiplet.dottedOrbit.sum {ι : Type} (s : Finset ι) (f : ι → V)
    (a : ∀ i, A.dottedOrbit (f i)) : A.dottedOrbit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro L
    simp only [Finset.sum_empty,map_zero]
    exact differentiableAt_const _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (a i).add A ih

theorem finite_observation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (L : E →ₗ[ℂ] ℂ) {f : ℂ → E} (h : DifferentiableAt ℂ f 0) :
    DifferentiableAt ℂ (fun z => L (f z)) 0 :=
  (L.toContinuousLinearMap.differentiableAt.comp 0 h)

theorem diagonal_polynomial (n : ℕ) (y : WeylPair) :
    DifferentiableAt ℂ (fun z => dottedPower n (diagonalEntries z y)) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  have h := differentiableAt_pi.mp (diagonal_analytic y)
  exact ((h 0).pow _).mul ((h 1).pow _)

theorem SpinMultiplet.dottedTensor.orbit {n : ℕ} {D : SpinSlots 1 (n+1) →ₗ[ℂ] V}
    (d : A.dottedTensor D) {v : V} (hv : v ∈ LinearMap.range D) : A.dottedOrbit v := by
  obtain ⟨X,rfl⟩ := hv
  obtain ⟨z,c,e⟩ := dotted_span n X
  rw [e,map_sum]
  apply SpinMultiplet.dottedOrbit.sum
  intro i L
  simp only [map_smul,d _ _,B.diagonal_dotted,starRingEnd_self_apply,smul_eq_mul]
  exact (finite_observation (L.comp D) (diagonal_polynomial n (z i))).const_mul _

variable {S : DottedSpin V WeylPair} {v : V} (b : DottedDecomposition A S v)

theorem DottedDecomposition.orbit : A.dottedOrbit ((b.frame A hu).Y v) := by
  obtain ⟨s,e⟩ := S.finite v
  rw [DottedFrame.Y,e,map_add,(b.frame A hu).column,map_sum]
  apply SpinMultiplet.dottedOrbit.add
  · intro L
    simp only [b.spin,B.diagonal_dotted,starRingEnd_self_apply]
    exact finite_observation (L.comp (S.fundamental v)) (diagonal_analytic (conj u))
  apply SpinMultiplet.dottedOrbit.sum
  intro i
  obtain ⟨D,a,h⟩ := b.tensors i
  rw [h]
  exact a.orbit A (a.range A (B.rotateTo hu)⁻¹ (LinearMap.mem_range_self D _))

#print axioms XuGap.SpinMultiplet.dottedOrbit.add
#print axioms XuGap.SpinMultiplet.dottedOrbit.sum
#print axioms XuGap.finite_observation
#print axioms XuGap.diagonal_polynomial
#print axioms XuGap.SpinMultiplet.dottedTensor.orbit
#print axioms XuGap.DottedDecomposition.orbit

end XuGap
