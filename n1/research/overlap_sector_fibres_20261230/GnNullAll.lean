import GnLength
import GsSupport

/-!
# For continuous finite sections the integral null space is the pointwise null space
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
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : Measure X} {u : Code T X}

theorem null_sections (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (h : Good g μ Q u u) :
    realize g u = 0 ↔ ∀ x, letI := (Q x).normed
      evaluate Q x u = 0 := by
  letI := r.2.1
  constructor
  · intro e
    have n : ∫ x, length Q u x ^ 2 ∂μ = 0 := by
      rw [← norm_realize h,e,norm_zero]
      norm_num
    have c : Continuous (fun x => length Q u x ^ 2) := (continuous_length h).pow 2
    have y : (fun x => length Q u x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun x => sq_nonneg _))
        (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp n
    have w : (⟨coeff Q u u,h.1⟩ : C(X,ℂ)) = 0 := by
      apply SectorSpectrum.faithful g s b r
      filter_upwards [y] with x hx
      change coeff Q u u x = 0
      rw [square,show length Q u x ^ 2 = 0 from hx,Complex.ofReal_zero]
    intro x
    letI := (Q x).normed
    letI := (Q x).inner
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (ContinuousMap.congr_fun w x)
  · intro e
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← h.2]
    refine (integral_congr_ae ?_).trans (integral_zero X ℂ)
    apply Eventually.of_forall
    intro x
    letI := (Q x).normed
    letI := (Q x).inner
    rw [coeff,e x,inner_zero_left]

#print axioms SectorIntegral.null_sections
end SectorIntegral
