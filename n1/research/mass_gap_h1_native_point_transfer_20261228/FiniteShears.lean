import D4Bridge.FiniteRestriction
import D4Bridge.ShearEquivalence

/-! A local finiteness criterion equivalent to diagonal polynomial readings for measured fields. -/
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

omit [TopologicalSpace Λ] [MeasurableSpace Λ] in
theorem generated_orbit (A : Λ →* Module.End ℂ V) (v : V) (P : Submodule ℂ V)
    [FiniteDimensional ℂ P] (e : ∀ g, A g v ∈ P) :
    ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ v ∈ S ∧ ∀ g : Λ, ∀ x ∈ S, A g x ∈ S := by
  let S := Submodule.span ℂ (Set.range (fun g => A g v))
  have sub : S ≤ P := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact e g)
  have mem (g : Λ) : A g v ∈ S := Submodule.subset_span ⟨g,rfl⟩
  refine ⟨S,Submodule.finiteDimensional_of_le sub,by simpa using mem 1,fun g => ?_⟩
  change S ≤ S.comap (A g)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact (show A g (A l v) ∈ S by rw [← Module.End.mul_apply,← map_mul]; exact mem _)

theorem shear_continuous (h : shearPolynomial B A) : continuousShears B A := by
  intro v p
  obtain ⟨n,a,b,w,r⟩ := h v
  have k (z : ℂ) := r (upperLift B z) z (upper_matrix B z)
  simp_rw [k,map_sum,map_smul,smul_eq_mul]
  have st : Continuous (fun z : ℂ => conj z) := continuous_star
  fun_prop

variable (par : testParity C) (det : slotDetection C) (cover : pointLabels C)

include par det cover in
theorem diagonal_finite (h : diagonalOrbits C B) : finiteSpinOrbits (pointAction par det cover) := by
  intro v
  obtain ⟨n,w,u,r⟩ := point_expansion par det cover h v
  letI := Module.Finite.span_of_finite ℂ (Set.finite_range u)
  apply generated_orbit _ _ (Submodule.span ℂ (Set.range u))
  intro g
  rw [r]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

include par det cover in
theorem diagonal_iff_finite : diagonalOrbits C B ↔
    spinFactors B (pointAction par det cover) ∧ continuousShears B (pointAction par det cover) ∧
      finiteSpinOrbits (pointAction par det cover) := by
  rw [← shear_iff_diagonal par det cover]
  exact ⟨fun h => ⟨fun _ _ => shear_factors h,shear_continuous h,
    diagonal_finite par det cover (diagonal_of_shear par det cover h)⟩,
    fun ⟨f,c,q⟩ => finite_shear f c q⟩

#print axioms XuGap.NativeSchwartz.generated_orbit
#print axioms XuGap.NativeSchwartz.shear_continuous
#print axioms XuGap.NativeSchwartz.diagonal_finite
#print axioms XuGap.NativeSchwartz.diagonal_iff_finite
end XuGap.NativeSchwartz
