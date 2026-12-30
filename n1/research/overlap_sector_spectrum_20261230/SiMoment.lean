import SiClaim
import GaEnd

/-!
# Moments and the square norm in the given spectral coordinates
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

theorem moments (s : Seed T) (r : Readout T g μ) (l : FieldMap T g z ρ)
    (V : T.L) (k : Corner T (z V)) (n : ℕ) :
    ∫ x, ρ V x ^ n ∂μ = ⟪(T.Ω : T.H),(z V ^ n) T.Ω⟫_ℂ := by
  let B := g.symm (ρ V)
  have e := r.2.2 (B ^ n)
  rw [map_pow,show g B = ρ V from g.apply_symm_apply _] at e
  have d : (B ^ n).val = B.val ^ n := map_pow S.subtype B n
  simp_rw [ContinuousMap.pow_apply] at e
  rw [d,(same_powers s k (l V) n).1] at e
  exact e

theorem square (s : Seed T) (r : Readout T g μ) (l : FieldMap T g z ρ) (V : T.L) :
    ∫ x, ‖ρ V x‖ ^ 2 ∂μ = ‖z V T.Ω‖ ^ 2 := by
  let B := g.symm (ρ V)
  have e := r.2.2 (star B * B)
  rw [map_mul,map_star,show g B = ρ V from g.apply_symm_apply _] at e
  have h (x : X) : (star (ρ V) * ρ V) x = ((‖ρ V x‖ ^ 2 : ℝ) : ℂ) := by
    change conj (ρ V x) * ρ V x = _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change _ = ⟪(T.Ω : T.H),B.val.adjoint (B.val T.Ω)⟫_ℂ at e
  simp_rw [h] at e
  rw [integral_complex_ofReal,ContinuousLinearMap.adjoint_inner_right,
    show B.val T.Ω = z V T.Ω from (l V).2 _ s.vacuum_trans,inner_self_eq_norm_sq_to_K] at e
  exact Complex.ofReal_injective (by simpa using e)

theorem positive (s : Seed T) (r : Readout T g μ) (l : FieldMap T g z ρ)
    (V : T.L) (k : Corner T (z V)) : z V ≠ 0 → 0 < μ {x | ρ V x ≠ 0} := by
  intro t
  apply pos_iff_ne_zero.mpr
  intro e
  have a : ∀ᵐ x ∂μ, ρ V x = 0 := ae_iff.mpr e
  have y : ∫ x, ‖ρ V x‖ ^ 2 ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [a] with x b
    simp [b]
  rw [square s r l V] at y
  exact (sq_pos_iff.mpr (norm_ne_zero_iff.mpr ((detect s k).mp t))).ne' y

#print axioms SectorSign.moments
#print axioms SectorSign.square
#print axioms SectorSign.positive
end SectorSign
