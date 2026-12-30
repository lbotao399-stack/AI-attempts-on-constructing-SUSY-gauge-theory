import FdLayerBound
import FdLayerLinear
import FdApprox

/-!
# A scalar estimate for replacing a testing vector by a graph approximation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I} {K : I → I → ℂ}
variable {τ : ℝ} {f : Test} {u i b e : I} {D : Set I}

theorem layer_norm (B : T.U.BorelCalculus) (q : TraceZero A) {N m : ℕ}
    (d : Bilateral T A V N m) (τ : ℝ) (f : Test) (v : T.U.smooth) :
    ∃ L : ℝ, ∀ (w : T.U.smooth), Integrable (layerPair B A τ V f v w) →
      ‖∫ t, layerPair B A τ V f v w t‖ ≤ L * ‖(T.U.energy m w : T.H)‖ := by
  obtain ⟨L,h⟩ := layer_estimate B q d τ f v
  refine ⟨(∫ t, decayTime t) * L,fun w j => ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have g := (decay_integrable.mul_const L).mul_const ‖(T.U.energy m w : T.H)‖
  exact (integral_mono j.norm g (h w)).trans_eq (by rw [integral_mul_const,integral_mul_const])

#print axioms FieldReconstruction.layer_norm
end FieldReconstruction
