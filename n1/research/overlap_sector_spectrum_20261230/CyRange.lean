import CyBuild

/-!
# The full invariant subspace is the image of L²
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    {μ : Measure X}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

variable [T2Space X] [IsFiniteMeasure μ]
  {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}
  (w : ∀ f : C(X,ℂ), U (ContinuousMap.toLp 2 μ ℂ f) = orbit T g f)

include w

omit [T2Space X] in
theorem generator (B : S) :
    U (ContinuousMap.toLp 2 μ ℂ (g B)) = B.val (T.Ω : T.H) := by
  rw [w]
  change (g.symm (g B)).val T.Ω = _
  rw [g.symm_apply_apply]

theorem to_fixed (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (f : Lp ℂ 2 μ) : Fixed T (U f) := by
  have j : IsClosed (U ⁻¹' (fixedSpace T : Set T.H)) :=
    (MixedVacuum.closed T).preimage U.continuous
  refine closure_minimal ?_ j (test_dense g r f)
  rintro _ ⟨h,rfl⟩
  change Fixed T (U (ContinuousMap.toLp 2 μ ℂ h))
  rw [w]
  exact sent s ((b _).mp (g.symm h).2) (x := (T.Ω : T.H)) s.vacuum_trans

omit [T2Space X] in
theorem from_fixed (s : Seed T) (a : Graded T) (b : AlgebraOf T S)
    (v : T.H) (hv : Fixed T v) : ∃ f, U f = v := by
  have j : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
  change v ∈ Set.range U
  rw [← j.closure_eq]
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨A,p,d⟩ := approximate s hv hε
  obtain ⟨Z,z,k,m,l,h⟩ := SectorLimit.lift_exists s a (canonical T) p
  let B : S := ⟨Z,(b Z).mpr l.1⟩
  have y : Z T.Ω = (proj T (A T.Ω) : T.H) :=
    SectorPurity.lift_vac s ⟨z,k,m,l,h⟩
  refine ⟨Z T.Ω,⟨_,generator g w B⟩,?_⟩
  rwa [y,dist_comm,dist_eq_norm]

#print axioms CyclicSpectrum.generator
#print axioms CyclicSpectrum.to_fixed
#print axioms CyclicSpectrum.from_fixed
end CyclicSpectrum
