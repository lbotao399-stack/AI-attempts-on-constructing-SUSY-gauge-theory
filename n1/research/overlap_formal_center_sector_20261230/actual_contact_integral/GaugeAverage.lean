import GaugeTrace
import BochnerLayer

/-! A genuinely integrated source identity for variable mixed factors.
The AE hypothesis can hold even when the pointwise mixed sum jumps. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Actual1655 Contact1655 Finset
open scoped Polynomial
namespace Gauge1655
variable {Ω I R : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype I] [LinearOrder I]

theorem integratedSpectator (d : Data (bochner μ) I R) (e : Frame I)
    (u v : ℂ) (uv : u*v = 1) (w : Ω → ℂ) (r s : Fin 6 → R)
    (c : ℂ) (P : Fin 6 → ℂ[X]) (Z : ℂ[X])
    (law : ∀ p, Law d e u v [r p] [s p] w (P p)) (vac : Law d e u v [] [] w Z)
    (h : ∀ᵐ x ∂μ, ∑ p, minorAt d [r p] [s p] x = c) :
    ∑ p, P p = Polynomial.C c * Z := by
  apply Polynomial.ext
  intro k
  let z := fun x => (ordP e (d.C * d.D x) d.C []).coeff k
  let f := fun p x => w x * (minorAt d [r p] [s p] x * z x)
  have good (p) : (bochner μ).good (f p) :=
    ((law p).balanced uv rfl k).1
  have hp (p) : (P p).coeff k = (bochner μ).integrate (f p) :=
    ((law p).balanced uv rfl k).2
  have hz : (bochner μ).good (fun x => w x * z x) ∧
      Z.coeff k = (bochner μ).integrate (fun x => w x * z x) := by
    simpa [minorAt,dual,dualRows,Contact1655.minor,lastDet,z] using vac.balanced uv rfl k
  rw [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  simp only [hp]
  rw [← intSum (bochner μ) _ f (fun p _ => good p),hz.2,← (bochner μ).scale c hz.1]
  apply integral_congr_ae
  exact h.mono fun x hx => by
    simp only [f,← Finset.mul_sum,← Finset.sum_mul,hx]
    ring

/-- Extend a supported integrand by zero in the ambient measure. -/
theorem ambient {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {S : Set X} (hs : MeasurableSet S) {f : S → ℂ} {b : ℂ}
    (a : (onSupport ν S).good f ∧ b = (onSupport ν S).integrate f) :
    Integrable (extendZero f) ν ∧ b = ∫ x, extendZero f x ∂ν := by
  have h := extendZero_integral ν hs a.1
  exact ⟨h.1,a.2.trans h.2⟩

end Gauge1655
