import UvPClaim
import EqSelect
import HtEnd

/-!
# The adjoint coordinate of a local polynomial is its central compression
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum SectorHeat
namespace PolynomialHeat
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
    {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}

theorem compress (u : Realization T g μ U) (v : T.H) :
    U (U.toContinuousLinearMap.adjoint v) = (proj T v : T.H) := by
  have h : Fixed T (proj T v) := (canonical T v).1
  rw [← adjoint_test u _ h]
  congr 1
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  exact ((canonical T v).2 (U f) ((u.1 _).mpr ⟨f,rfl⟩)).symm

theorem reading (s : Seed T) [IsFiniteMeasure μ] (u : Realization T g μ U)
    {E : T.H → T.U.smooth} (p : Projection T E) {A : localPoly T} {Z : S}
    (l : SectorLimit.LiftFor T E A.val Z.val) :
    coefficient (T := T) U (A.val T.Ω) =ᵐ[μ] g Z := by
  rw [proj_unique p] at l
  have k := (u.2.2 Z (U.toContinuousLinearMap.adjoint T.Ω)
    (U.toContinuousLinearMap.adjoint (A.val T.Ω))).mpr (by
      rw [adjoint_test u _ s.vacuum_trans,compress u,SectorPurity.lift_vac s l])
  filter_upwards [k,CyclicSpectrum.vacuum u] with x h t
  exact h.trans (by rw [t,mul_one])

#print axioms PolynomialHeat.compress
#print axioms PolynomialHeat.reading
end PolynomialHeat
