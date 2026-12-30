import GsClaim

/-!
# Real restriction of the transported vacuum functional
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

def embedReal (f : C(X,ℝ)) : C(X,ℂ) := ⟨fun x => (f x : ℂ),by fun_prop⟩

def stateMap (T : Theory) {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (e : S ≃⋆ₐ[ℂ] C(X,ℂ)) : C(X,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟪(T.Ω : T.H),(e.symm f).val (T.Ω : T.H)⟫_ℂ
  map_add' f h := by
    have a : e.symm (f+h) = e.symm f + e.symm h := e.symm.map_add' f h
    rw [a]
    exact inner_add_right _ _ _
  map_smul' z f := by
    have a : e.symm (z • f) = z • e.symm f := e.symm.map_smul' z f
    rw [a]
    exact inner_smul_right _ _ _

theorem state_star (f : C(X,ℂ)) :
    stateMap T g (star f) = conj (stateMap T g f) := by
  change ⟪(T.Ω : T.H),(g.symm (star f)).val (T.Ω : T.H)⟫_ℂ = _
  rw [map_star]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).trans (inner_conj_symm _ _).symm

theorem positive_real (f : C(X,ℝ)) (p : ∀ x, 0 ≤ f x) :
    0 ≤ (stateMap T g (embedReal f)).re := by
  let u : C(X,ℂ) := ⟨fun x => (√(f x) : ℂ),by fun_prop⟩
  have h : embedReal f = star u * u := by
    apply ContinuousMap.ext
    intro x
    change (f x : ℂ) = conj ((√(f x) : ℝ) : ℂ) * (√(f x) : ℂ)
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (p x)]
  rw [h]
  change 0 ≤ (⟪(T.Ω : T.H),(g.symm (star u * u)).val (T.Ω : T.H)⟫_ℂ).re
  rw [map_mul,map_star]
  let B := (g.symm u).val
  change 0 ≤ (⟪(T.Ω : T.H),B.adjoint (B T.Ω)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right,← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
  exact sq_nonneg _

open scoped CompactlySupported

def realMap (T : Theory) {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (e : S ≃⋆ₐ[ℂ] C(X,ℂ)) : C_c(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (stateMap T e (embedReal f.toContinuousMap)).re
  map_add' f h := by
    have a : embedReal (f+h).toContinuousMap =
        embedReal f.toContinuousMap + embedReal h.toContinuousMap := by
      apply ContinuousMap.ext
      exact fun _ => Complex.ofReal_add _ _
    rw [a,map_add,Complex.add_re]
  map_smul' r f := by
    have a : embedReal (r • f).toContinuousMap =
        (r : ℂ) • embedReal f.toContinuousMap := by
      apply ContinuousMap.ext
      exact fun _ => Complex.ofReal_mul _ _
    rw [a,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
    rfl

theorem real_positive (f : C_c(X,ℝ)) (p : 0 ≤ f) : 0 ≤ realMap T g f :=
  positive_real g _ p

#print axioms SectorSpectrum.embedReal
#print axioms SectorSpectrum.stateMap
#print axioms SectorSpectrum.state_star
#print axioms SectorSpectrum.positive_real
#print axioms SectorSpectrum.realMap
#print axioms SectorSpectrum.real_positive
end SectorSpectrum
