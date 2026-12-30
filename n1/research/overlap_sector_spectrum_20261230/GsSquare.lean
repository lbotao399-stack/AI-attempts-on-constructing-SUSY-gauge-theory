import GsAlgebra
import GsFunctional

/-!
# Positive continuous densities give bounded positive operators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

omit [CompactSpace X] in
theorem positive_inverse (f : C(X,ℝ)) (p : ∀ x, 0 ≤ f x) :
    ∀ v : T.H, 0 ≤ (⟪v,(g.symm (embedReal f)).val v⟫_ℂ).re := by
  let u : C(X,ℂ) := ⟨fun x => (√(f x) : ℂ),by fun_prop⟩
  have h : embedReal f = star u * u := by
    apply ContinuousMap.ext
    intro x
    change (f x : ℂ) = conj ((√(f x) : ℝ) : ℂ) * (√(f x) : ℂ)
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (p x)]
  intro v
  rw [h,map_mul,map_star]
  let B := (g.symm u).val
  change 0 ≤ (⟪v,B.adjoint (B v)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right,← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem inverse_interval (i : Isometry g) {c : ℝ} (hc : 0 ≤ c)
    (f : C(X,ℝ)) (p : ∀ x, 0 ≤ f x ∧ f x ≤ c) :
    Interval T (g.symm (embedReal f)).val c := by
  let B := g.symm (embedReal f)
  have n : ‖B.val‖ ≤ c := by
    have r : ‖g B‖ = ‖B‖ := i.norm_map_of_map_zero (map_zero g) B
    change ‖B‖ ≤ c
    rw [← r,show g B = embedReal f from g.apply_symm_apply _]
    apply (ContinuousMap.norm_le _ hc).mpr
    intro x
    change ‖(f x : ℂ)‖ ≤ c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p x).1]
    exact (p x).2
  refine ⟨?_,n,fun v => ⟨positive_inverse g f (fun x => (p x).1) v,?_⟩⟩
  · have a : star (embedReal f) = embedReal f :=
      ContinuousMap.ext fun x => Complex.conj_ofReal (f x)
    have e : star B = B := by
      unfold B
      rw [← map_star,a]
    exact congrArg Subtype.val e
  · calc
      _ ≤ ‖⟪v,B.val v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖B.val v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (c * ‖v‖) := mul_le_mul_of_nonneg_left
        ((B.val.le_opNorm v).trans (mul_le_mul_of_nonneg_right n (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring

#print axioms SectorSpectrum.positive_inverse
#print axioms SectorSpectrum.inverse_interval
end SectorSpectrum
