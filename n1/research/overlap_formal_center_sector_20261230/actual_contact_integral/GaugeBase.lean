import Mathlib.Data.Complex.Basic

/-! Pointwise algebra with an integral linear on a certified class.
BochnerLayer realizes this interface on finite measure spaces. -/
set_option autoImplicit false
noncomputable section
namespace Gauge1655

structure IntGood (X : Type) where
  good : (X → ℂ) → Prop
  const (z : ℂ) : good (fun _ => z)
  add {f g} : good f → good g → good (fun x => f x + g x)
  mul {f g} : good f → good g → good (fun x => f x * g x)
  integrate : (X → ℂ) → ℂ
  additive {f g} : good f → good g →
    integrate (fun x => f x + g x) = integrate f + integrate g
  scale (z : ℂ) {f} : good f → integrate (fun x => z * f x) = z * integrate f

end Gauge1655
