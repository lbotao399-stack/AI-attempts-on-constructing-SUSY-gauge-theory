import LiOpsClaim
import LiUniform
import GsPositive
import GsSquare

/-!
# Order intervals on the full Hilbert space agree with essential real bounds
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
    {μ : Measure X} {P : Set X → S} {A B : Set X}

theorem interval [CompactSpace X] [T2Space X]
    (s : Seed T) (b : AlgebraOf T S) (i : Isometry g) (r : Readout T g μ)
    {D : S} {f : X → ℂ} (u : (g D : X → ℂ) =ᵐ[μ] f) {c : ℝ} (k : 0 ≤ c) :
    DominatedState.Interval T D.val c ↔
      ∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ c := by
  constructor
  · intro h
    filter_upwards [u] with x e
    rw [← e]
    exact ⟨(congrArg Complex.im (coordinate_real g h x)).symm,
      coordinate_interval g b i h x⟩
  · intro h
    let F : C(X,ℝ) := ⟨fun x => (g D x).re,Complex.continuous_re.comp (g D).continuous⟩
    have p := full_support g s b r
    have e : g D = embedReal F := by
      apply eq_of_ae p
      filter_upwards [h,u] with x y m
      change g D x = ((g D x).re : ℂ)
      rw [m]
      exact Complex.ext rfl y.1
    have j : ∀ x, 0 ≤ F x ∧ F x ≤ c := by
      apply everywhere p (isClosed_Icc.preimage F.continuous)
      filter_upwards [h,u] with x y m
      change 0 ≤ (g D x).re ∧ (g D x).re ≤ c
      rw [m]
      exact y.2
    have l := inverse_interval g i k F j
    rwa [← e,g.symm_apply_apply] at l

#print axioms SectorLInfinity.interval
end SectorLInfinity
