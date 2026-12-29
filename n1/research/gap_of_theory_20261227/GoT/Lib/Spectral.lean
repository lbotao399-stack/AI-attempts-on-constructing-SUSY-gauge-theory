import GoT.Compat
import GoT.Lib.Terms

/-!
# The joint functional calculus of energy and momentum

Upstream assumes this data (`JointSpectrum`, and `JointInterior` in main). Here the calculus belongs to a
Poincaré representation: characters go to translations, and it is covariant.
-/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace
open Complex MeasureTheory

namespace GoT

/-- Bounded Borel functions of the energy-momentum `p`. -/
def BddSymbol (f : E4 → ℂ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ p, ‖f p‖ ≤ C

/-- `exp i (t p⁰ - x·p)`, the value of the translation `U(x)` at the point `p` of the spectrum. -/
def character (x p : E4) : ℂ := cexp (I * ((x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ : ℝ) : ℂ))

/-- `f ↦ f(H, P)` for bounded Borel `f`, with the spectral measure `μ v` of each vector. -/
structure PoincareRep.Calculus {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : PoincareRep H) where
  read : (E4 → ℂ) → H →L[ℂ] H
  μ : H → Measure E4
  finite : ∀ v, IsFiniteMeasure (μ v)
  support : ∀ v, μ v forwardConeᶜ = 0
  one : read (fun _ => 1) = 1
  add : ∀ f g, BddSymbol f → BddSymbol g → read (fun p => f p + g p) = read f + read g
  smul : ∀ (c : ℂ) f, BddSymbol f → read (fun p => c * f p) = c • read f
  mul : ∀ f g, BddSymbol f → BddSymbol g → read (fun p => f p * g p) = read f * read g
  star : ∀ f, BddSymbol f → ∀ v w, ⟪read f v, w⟫_ℂ = ⟪v, read (fun p => conj (f p)) w⟫_ℂ
  bound : ∀ f, BddSymbol f → ∀ C : ℝ, (∀ p, ‖f p‖ ≤ C) → ‖read f‖ ≤ C
  measure : ∀ f, BddSymbol f → ∀ v, ⟪v, read f v⟫_ℂ = ∫ p, f p ∂μ v
  square : ∀ f, BddSymbol f → ∀ v, ‖read f v‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ v
  trans : ∀ x v, read (character x) v = U.trans x v
  low : ∀ E v, v ∈ U.low E ↔ read ({p | p 0 ≤ E}.indicator 1) v = v
  /-- Multiplication by `p μ` is the generator `P μ`, on vectors of bounded energy. -/
  generator : ∀ f, BddSymbol f → ∀ E, (∀ p, E < p 0 → f p = 0) → ∀ (v : H) (w : U.smooth) (μ : Fin 4),
    (w : H) = read f v → (U.P μ w : H) = read (fun p => p μ * f p * forwardCone.indicator 1 p) v
  covariant : ∀ (A : SL2) f, BddSymbol f → ∀ v,
    U.lor A (read (fun p => f (lorentz A p)) v) = read f (U.lor A v)

/-- The fields of `Calculus` that do not mention `low`, `P` or the Lorentz group. -/
structure PoincareRep.BorelCalculus {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : PoincareRep H) where
  read : (E4 → ℂ) → H →L[ℂ] H
  μ : H → Measure E4
  finite : ∀ v, IsFiniteMeasure (μ v)
  support : ∀ v, μ v forwardConeᶜ = 0
  one : read (fun _ => 1) = 1
  add : ∀ f g, BddSymbol f → BddSymbol g → read (fun p => f p + g p) = read f + read g
  smul : ∀ (c : ℂ) f, BddSymbol f → read (fun p => c * f p) = c • read f
  mul : ∀ f g, BddSymbol f → BddSymbol g → read (fun p => f p * g p) = read f * read g
  star : ∀ f, BddSymbol f → ∀ v w, ⟪read f v, w⟫_ℂ = ⟪v, read (fun p => conj (f p)) w⟫_ℂ
  bound : ∀ f, BddSymbol f → ∀ C : ℝ, (∀ p, ‖f p‖ ≤ C) → ‖read f‖ ≤ C
  measure : ∀ f, BddSymbol f → ∀ v, ⟪v, read f v⟫_ℂ = ∫ p, f p ∂μ v
  square : ∀ f, BddSymbol f → ∀ v, ‖read f v‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ v
  trans : ∀ x v, read (character x) v = U.trans x v

end GoT
