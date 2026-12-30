import CyIndicators

/-!
# Recovering all central indicators and diagonal field values
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
  {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}

theorem adjoint_test (p : Realization T g μ U) (v : T.H) (h : Fixed T v) :
    U (U.toContinuousLinearMap.adjoint v) = v := by
  obtain ⟨f,rfl⟩ := (p.1 v).mp h
  rw [inverse]

theorem setup (s : Seed T) (b : AlgebraOf T S) [IsFiniteMeasure μ]
    (p : Realization T g μ U) {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)}
    {φ : T.L → X → ℂ} (k : Implements T g z φ) :
    Coordinates T μ z φ (fun v x => U.toContinuousLinearMap.adjoint v x)
      (fun A => U (flag μ A)) := by
  refine ⟨vacuum p,?_,?_,p.2.1 _ (full_flag μ),?_⟩
  · intro V v h
    obtain ⟨B,l,_,j⟩ := k V
    simp only [j,← l.2 v h]
    apply (p.2.2 B _ _).mpr
    rw [adjoint_test p _ h,adjoint_test p _ (sent s ((b _).mp B.2) h)]
  · intro v _
    exact (Lp.memLp (U.toContinuousLinearMap.adjoint v)).integrable (by norm_num)
  · intro A h
    exact ⟨(p.1 _).mpr ⟨_,rfl⟩,fun v _ => read_flag U A h v⟩

theorem coordinates : CoordinateClaim := by
  intro T s a X _ _ _ _ _ S g μ b r E e z q
  haveI := r.2.1
  obtain ⟨U,p,_⟩ := cyclic s a g μ b r
  have choose_lift (V : T.L) : ∃ B : S, Lifts T (z V) B.val ∧ ‖B.val‖ = ‖z V‖ := by
    obtain ⟨B,⟨l,u⟩,_⟩ := (SectorValue.algebra s a E e z q V).2.2.2
    exact ⟨⟨B,(b _).mpr l.1⟩,l,u⟩
  choose B k m using choose_lift
  have l : Implements T g z (fun V x => g (B V) x) := fun V =>
    ⟨B V,k V,m V,fun _ => rfl⟩
  exact ⟨_,_,_,l,setup s b p l⟩

#print axioms CyclicSpectrum.adjoint_test
#print axioms CyclicSpectrum.setup
#print axioms CyclicSpectrum.coordinates
end CyclicSpectrum
