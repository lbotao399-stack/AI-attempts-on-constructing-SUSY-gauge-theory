import GnIntegralCore

/-!
# Continuous norms and squared norms in the integral kernel
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]

variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
variable {Q : X → Fiber T}
variable [MeasurableSpace X] {μ : Measure X} {u : Code T X}

omit [MeasurableSpace X] in
theorem square (Q : X → Fiber T) (u : Code T X) (x : X) :
    coeff Q u u x = ((length Q u x ^ 2 : ℝ) : ℂ) := by
  letI := (Q x).normed
  letI := (Q x).inner
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (evaluate Q x u)

theorem continuous_length (h : Good g μ Q u u) : Continuous (length Q u) := by
  have e : length Q u = fun x => Real.sqrt (coeff Q u u x).re := by
    funext x
    rw [square,Complex.ofReal_re,Real.sqrt_sq]
    letI := (Q x).normed
    exact norm_nonneg _
  rw [e]
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp h.1)

theorem norm_realize (h : Good g μ Q u u) :
    ‖realize g u‖ ^ 2 = ∫ x, length Q u x ^ 2 ∂μ := by
  have z := h.2
  simp only [square,integral_complex_ofReal,inner_self_eq_norm_sq_to_K] at z
  apply Complex.ofReal_injective
  rw [z,Complex.ofReal_pow]
  rfl

#print axioms SectorIntegral.square
#print axioms SectorIntegral.continuous_length
#print axioms SectorIntegral.norm_realize
end SectorIntegral
