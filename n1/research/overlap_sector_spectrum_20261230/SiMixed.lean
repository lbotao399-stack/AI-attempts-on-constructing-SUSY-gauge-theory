import SiMoment

/-!
# All mixed moments of the value and its conjugate in the spectral representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    {g : S ≃⋆ₐ[ℂ] C(X,ℂ)} {μ : Measure X}
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} {ρ : T.L →ₗ[ℂ] C(X,ℂ)}

theorem mixed (s : Seed T) (r : Readout T g μ) (l : FieldMap T g z ρ)
    (V : T.L) (k : Corner T (z V)) (m n : ℕ) :
    ∫ x, conj (ρ V x ^ m) * ρ V x ^ n ∂μ =
      ⟪(z V ^ m) T.Ω,(z V ^ n) T.Ω⟫_ℂ := by
  let B := g.symm (ρ V)
  have e := r.2.2 (star (B ^ m) * B ^ n)
  rw [map_mul,map_star,map_pow,map_pow,show g B = ρ V from g.apply_symm_apply _] at e
  have d (i : ℕ) : (B ^ i).val = B.val ^ i := map_pow S.subtype B i
  change _ = ⟪(T.Ω : T.H),(B ^ m).val.adjoint ((B ^ n).val T.Ω)⟫_ℂ at e
  simp_rw [ContinuousMap.mul_apply,ContinuousMap.star_apply,ContinuousMap.pow_apply] at e
  rw [ContinuousLinearMap.adjoint_inner_right,d,d,(same_powers s k (l V) m).1,
    (same_powers s k (l V) n).1] at e
  exact e

#print axioms SectorSign.mixed
end SectorSign
