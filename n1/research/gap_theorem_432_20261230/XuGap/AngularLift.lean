import Mathlib

/-!
# The mean-zero angular operation on a finite harmonic expansion

A is the dual of the mean-zero coefficient space and B the dual
of the one-form space. The map d is the transpose of differentiation.
An arc gives the derivative of evaluation by the usual chain rule.
Work on the Euclidean angular coefficients, without boosting any
non-spatial separated Hilbert-space product.
-/

open MeasureTheory

open scoped InnerProductSpace

noncomputable section

namespace XuGap

structure AngularExpansion (Ω A B : Type*) [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  ev : Ω → A
  int : Integrable ev μ
  zero : (∫ w, ev w ∂μ) = 0
  d : B →ₗ[ℂ] A
  arc : ∀ u w, ∃ (c : ℝ → A) (v : ℝ → B), c 0 = ev u ∧ c 1 = ev w ∧
    ∀ t, HasDerivAt c (d (v t)) t

variable {Ω A B : Type*} [MeasurableSpace Ω] [NormedAddCommGroup A]
  [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  (D : AngularExpansion Ω A B)

theorem AngularExpansion.constant_test (l : A →L[ℂ] ℂ)
    (h : ∀ b, l (D.d b) = 0) (u w : Ω) : l (D.ev u) = l (D.ev w) := by
  obtain ⟨c,v,hu,hw,hc⟩ := D.arc u w
  have hd (t : ℝ) : HasDerivAt (l ∘ c) 0 t := by
    have k := (l.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hc t)
    change HasDerivAt (l ∘ c) (l (D.d (v t))) t at k
    rwa [h] at k
  rw [← hu, ← hw]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 0 1

variable [FiniteDimensional ℂ A]

theorem AngularExpansion.zero_test (l : A →L[ℂ] ℂ)
    (h : ∀ b, l (D.d b) = 0) (w : Ω) : l (D.ev w) = 0 := by
  letI := FiniteDimensional.complete ℂ A
  letI := D.prob
  calc
    _ = ∫ _ : Ω, l (D.ev w) ∂D.μ := by simp
    _ = ∫ u, l (D.ev u) ∂D.μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => D.constant_test l h w u)
    _ = 0 := by rw [l.integral_comp_comm D.int, D.zero, map_zero]

theorem AngularExpansion.in_range (w : Ω) : D.ev w ∈ LinearMap.range D.d := by
  obtain ⟨y,hy,z,hz,e⟩ := (LinearMap.range D.d).exists_add_mem_mem_orthogonal (D.ev w)
  have ho := ((LinearMap.range D.d).mem_orthogonal' z).mp hz
  have h : ⟪z, D.ev w⟫_ℂ = 0 :=
    D.zero_test (innerSL ℂ z) (fun b => ho _ ⟨b, rfl⟩) w
  rw [e, inner_add_right, ho _ hy, zero_add, inner_self_eq_zero] at h
  rwa [e, h, add_zero]

variable [FiniteDimensional ℂ B]

theorem AngularExpansion.lift_exists (w : Ω) :
    ∃ b ∈ (LinearMap.ker D.d)ᗮ, D.d b = D.ev w := by
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (D.in_range w)
  obtain ⟨y,hy,z,hz,e⟩ := (LinearMap.ker D.d).exists_add_mem_mem_orthogonal x
  rw [e, map_add, LinearMap.mem_ker.mp hy, zero_add] at hx
  exact ⟨z,hz,hx⟩

def AngularExpansion.lift (w : Ω) : B := (D.lift_exists w).choose

theorem AngularExpansion.perp (w : Ω) : D.lift w ∈ (LinearMap.ker D.d)ᗮ :=
  (D.lift_exists w).choose_spec.1

theorem AngularExpansion.evaluation (w : Ω) : D.d (D.lift w) = D.ev w :=
  (D.lift_exists w).choose_spec.2

theorem AngularExpansion.unique (w : Ω) (b : B) (hb : b ∈ (LinearMap.ker D.d)ᗮ)
    (he : D.d b = D.ev w) : b = D.lift w := by
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp (LinearMap.ker D.d).orthogonal_disjoint)
  · rw [LinearMap.mem_ker, map_sub, he, D.evaluation, sub_self]
  · exact (LinearMap.ker D.d)ᗮ.sub_mem hb (D.perp w)

/-- The adjoint of the one-form action also intertwines d. In a
unitary compact representation its complexified action has this
property without the boost itself being unitary. -/
theorem AngularExpansion.stabilizer (w : Ω) (T : Module.End ℂ B)
    (S S' : Module.End ℂ A) (h : ∀ b, D.d (T b) = S (D.d b))
    (h' : ∀ b, D.d (LinearMap.adjoint T b) = S' (D.d b))
    (hw : S (D.ev w) = D.ev w) : T (D.lift w) = D.lift w := by
  apply D.unique
  · rw [Submodule.mem_orthogonal]
    intro b hb
    rw [← LinearMap.adjoint_inner_left]
    apply ((LinearMap.ker D.d).mem_orthogonal _).mp (D.perp w)
    rw [LinearMap.mem_ker, h', LinearMap.mem_ker.mp hb, map_zero]
  · rw [h, D.evaluation, hw]

end XuGap
