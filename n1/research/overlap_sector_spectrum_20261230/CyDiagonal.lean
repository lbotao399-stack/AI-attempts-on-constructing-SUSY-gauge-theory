import CyRange
import CyAE
import CyLeft

/-!
# Diagonal action on arbitrary L² classes via a common subsequence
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
theorem multiply_test (B : S) (f : C(X,ℂ)) :
    U.toContinuousLinearMap.adjoint (B.val (U (ContinuousMap.toLp 2 μ ℂ f))) =
      ContinuousMap.toLp 2 μ ℂ (g B * f) := by
  have e : B.val (U (ContinuousMap.toLp 2 μ ℂ f)) =
      U (ContinuousMap.toLp 2 μ ℂ (g B * f)) := by
    rw [w,w]
    change B.val ((g.symm f).val T.Ω) = (g.symm (g B * f)).val T.Ω
    rw [map_mul,g.symm_apply_apply]
    rfl
  rw [e,inverse]

theorem diagonal (r : Readout T g μ) (B : S) (f : Lp ℂ 2 μ) :
    U.toContinuousLinearMap.adjoint (B.val (U f)) =ᵐ[μ] fun x => g B x * f x := by
  let M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    U.toContinuousLinearMap.adjoint.comp (B.val.comp U.toContinuousLinearMap)
  obtain ⟨y,j,t⟩ := mem_closure_iff_seq_limit.mp (test_dense g r f)
  refine multiply_limit t ((M.continuous.tendsto _).comp t) (g B) ?_
  intro n
  obtain ⟨k,e⟩ := j n
  change M (y n) =ᵐ[μ] fun x => g B x * y n x
  rw [← e,show M (ContinuousMap.toLp 2 μ ℂ k) = ContinuousMap.toLp 2 μ ℂ (g B * k)
    from multiply_test g w B k]
  filter_upwards [(g B * k).coeFn_toLp (p := 2) (𝕜 := ℂ) μ,
    k.coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with x hx hy
  rw [hx,hy,ContinuousMap.mul_apply]

#print axioms CyclicSpectrum.multiply_test
#print axioms CyclicSpectrum.diagonal
end CyclicSpectrum
