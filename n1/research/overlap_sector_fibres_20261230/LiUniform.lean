import LiClaim
import GsSupport

/-!
# Closed conditions holding almost everywhere extend to the whole spectrum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

def FullSupport {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ V : Set X, IsOpen V → V.Nonempty → 0 < μ V

theorem everywhere {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (p : FullSupport μ) {Q : X → Prop}
    (h : IsClosed {x | Q x}) (e : ∀ᵐ x ∂μ, Q x) : ∀ x, Q x := by
  intro x
  by_contra j
  exact (p _ h.isOpen_compl ⟨x,j⟩).ne' (ae_iff.mp e)

theorem eq_of_ae {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
    [T2Space Y] {μ : Measure X} (p : FullSupport μ) {F G : C(X,Y)}
    (e : (F : X → Y) =ᵐ[μ] G) : F = G :=
  ContinuousMap.ext (everywhere p (isClosed_eq F.continuous G.continuous) e)

theorem unique_op {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    {g : S ≃⋆ₐ[ℂ] C(X,ℂ)} (s : Seed T) (b : AlgebraOf T S)
    (r : Readout T g μ) {B C : S} (e : (g B : X → ℂ) =ᵐ[μ] g C) : B = C := by
  apply g.injective
  apply sub_eq_zero.mp
  apply faithful g s b r
  filter_upwards [e] with x h
  exact sub_eq_zero.mpr h

#print axioms SectorLInfinity.FullSupport
#print axioms SectorLInfinity.everywhere
#print axioms SectorLInfinity.eq_of_ae
#print axioms SectorLInfinity.unique_op
end SectorLInfinity
