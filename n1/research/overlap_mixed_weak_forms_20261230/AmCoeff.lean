import AmAt
import IrOpposite
import IrDense

/-!
# Use only the vacuum pair of the weak identities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem coefficient (s : Seed T) {B : T.H →L[ℂ] T.H} (h : Commutes T B)
    {A D : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) (e : IsAdj A D) (x : E4) :
    ⟪ContinuousLinearMap.adjoint B (T.Ω : T.H),T.U.trans x (A T.Ω : T.H)⟫_ℂ =
      ⟪(D T.Ω : T.H),T.U.trans (-x) (B T.Ω)⟫_ℂ := by
  have t := h _ (at_local s x p) _ (at_adj e x) _ (omega_mem T) _ (omega_mem T)
  have a : Fixed T T.Ω := s.vacuum_trans
  rw [at_fixed a,at_fixed a] at t
  rw [ContinuousLinearMap.adjoint_inner_left,Move.inner_trans T.U (-x),neg_neg]
  exact t

#print axioms MixedVacuum.coefficient
end MixedVacuum
