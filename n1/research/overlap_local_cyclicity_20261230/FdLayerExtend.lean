import FdLayerInterior
import FdLayerLimit

/-!
# Full smooth testing follows from the energy graph core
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

theorem layer_extend (B : T.U.BorelCalculus) (q : TraceZero A) (d : SharpBound A)
    {W : Submodule ℂ T.U.smooth} (c : Core T W) (v : T.U.smooth) (y : T.H)
    (h : ∀ w ∈ W, ⟪(w : T.H),y⟫_ℂ = ∫ t, layerPair B A τ V f v w t)
    (w : T.U.smooth) : ⟪(w : T.H),y⟫_ℂ = ∫ t, layerPair B A τ V f v w t := by
  obtain ⟨N,m,j⟩ := d V
  obtain ⟨L,k⟩ := layer_norm B q j τ f v
  obtain ⟨x,hx,z⟩ := c w
  have g := (z m).const_mul L
  rw [mul_zero] at g
  have t : Tendsto (fun n => (∫ t, layerPair B A τ V f v w t) - ⟪(x n : T.H),y⟫_ℂ)
      atTop (𝓝 ((∫ t, layerPair B A τ V f v w t) - ⟪(w : T.H),y⟫_ℂ)) :=
    tendsto_const_nhds.sub ((hilbert z).inner tendsto_const_nhds)
  symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto' t.norm g fun n => ?_
  have a := layer_integrable B q d τ V f v
  rw [h _ (hx n),← integral_sub (a w) (a (x n))]
  have e := k (w-x n) (a _)
  rw [layer_sub] at e
  exact e

#print axioms FieldReconstruction.layer_extend
end FieldReconstruction
