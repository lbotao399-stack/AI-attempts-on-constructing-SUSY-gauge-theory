import FdLayerHeat
import FdLayerBound
import FdSharpJoint
import FdSharpOrbit

/-!
# Measurability and absolute convergence, without a support or continuity assumption on words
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

open GoT.Point

theorem layer_measurable (B : T.U.BorelCalculus) (q : TraceZero A) {N m : ℕ}
    (d : Bilateral T A V N m) (τ : ℝ) (f : Test) (v w : T.U.smooth) :
    AEStronglyMeasurable (layerPair B A τ V f v w) volume := by
  let a := fun t => A V (Deriv.tr (-clock t) f) (heated B v (τ-t)) (heated B w t)
  have e : layerPair B A τ V f v w = (Ioo 0 τ).indicator a := by
    funext t
    by_cases h : 0 < t ∧ t < τ
    · rw [indicator_of_mem (show t ∈ Ioo 0 τ from h),layerPair,dif_pos h]
      unfold a heated
      rw [dif_pos (sub_pos.mpr h.2),dif_pos h.1]
    rw [indicator_of_not_mem (show t ∉ Ioo 0 τ from h),layerPair,dif_neg h]
  rw [e,aestronglyMeasurable_indicator_iff measurableSet_Ioo]
  suffices ContinuousOn a (Ioo 0 τ) from this.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨L,P,l,k⟩ := trace_decay q d
  have u (t : ℝ) (x y : T.U.smooth) :
      ‖A V (Deriv.tr (-clock t) f) x y‖ ≤ L * sn P f *
        ‖(T.U.energy N x : T.H)‖ * ‖(T.U.energy m y : T.H)‖ := by
    refine (k t f x y).trans ?_
    have j : 0 ≤ sn P f := apply_nonneg _ _
    gcongr
    exact mul_le_of_le_one_left l (decay_le t)
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact form_limit (fun s => A V (Deriv.tr (-clock s) f)) N m _ u
    (u := fun s => heated B v (τ-s)) (y := heated B w)
    ((heated_cont B v N (sub_pos.mpr ht.2)).tendsto.comp
      (tendsto_const_nhds.sub (show Tendsto (fun s => s) (𝓝 t) (𝓝 t) from tendsto_id)))
    (heated_cont B w m ht.1).tendsto ((profile_cont d f _ _).tendsto t)

theorem layer_integrable (B : T.U.BorelCalculus) (q : TraceZero A) (b : SharpBound A)
    (τ : ℝ) (V : T.L) (f : Test) (v w : T.U.smooth) : Integrable (layerPair B A τ V f v w) := by
  obtain ⟨N,m,d⟩ := b V
  obtain ⟨L,h⟩ := layer_estimate B q d τ f v
  exact ((decay_integrable.mul_const L).mul_const ‖(T.U.energy m w : T.H)‖).mono'
    (layer_measurable B q d τ f v w) (Eventually.of_forall (h w))

theorem ordered_integral : LayerIntegralClaim := by
  intro T I B C E J A s r q d τ V f u i
  rw [← layer_match s r]
  exact layer_integrable B q d τ V f _ _

#print axioms FieldReconstruction.layer_measurable
#print axioms FieldReconstruction.layer_integrable
#print axioms FieldReconstruction.ordered_integral
end FieldReconstruction
