import OriginalHalfMultipletOrientation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OriginalQuarter
/-! Exact finite spin-coordinate and per-letter scalar adapters used for the
original-law free frame. They do not prove convergence or the physical Ward
identity used to determine the relative curvature covariance. -/

/-- Physical x=(t,x1,x2,x3), model u=(-x1,-x2,x3,t). -/
def uToX (k : Fin 4) : Fin 4 := ![1,2,3,0] k
def uSign (k : Fin 4) : GaussianInt := ![-1,-1,1,1] k
/-- Twice the model Wirtinger derivatives, dotted 0=-,1=+. -/
def modelTwice (a b : Fin 2) (k : Fin 4) : GaussianInt :=
  if b=1 then
    if a=0 then (![1,⟨0,-1⟩,0,0] : Fin 4→GaussianInt) k
    else (![0,0,1,⟨0,-1⟩] : Fin 4→GaussianInt) k
  else
    if a=0 then (![0,0,-1,⟨0,-1⟩] : Fin 4→GaussianInt) k
    else (![1,⟨0,1⟩,0,0] : Fin 4→GaussianInt) k

/-- Actual typed physical derivatives are uniformly 2i times model ones,
not unrelated factors on the two dotted components. -/
theorem physical_model_derivatives (a b : Fin 2) (k : Fin 4) :
    tmG (uToX k) a b * uSign k = (⟨0,1⟩ : GaussianInt) * modelTwice a b k := by
  have h : ∀ (a b : Fin 2) (k : Fin 4),
    tmG (uToX k) a b * uSign k = (⟨0,1⟩ : GaussianInt) * modelTwice a b k := by decide
  exact h a b k

/-- Per-letter scalar normalization. A and B are the actual physical free
fermion and curvature pair coefficients relative to model pair conventions.
The relation k1*B=k2*A is the actual old free Ward identity after coordinate
conversion. Both mixed charge brackets have coefficient m. -/
theorem frame_letter_normalization (A B k1 k2 l1 l2 m u x y : ℂ)
    (hk1 : k1 ≠ 0) (hu : u ≠ 0)
    (hpair : x*y=A) (hward : k1*B=k2*A)
    (hm1 : k1*l2=m) (hm2 : l1*k2=m) :
    let f := u*x/k1
    let h := k2*y/u
    f*h=B ∧ k1*f=u*x ∧ k2*y=u*h ∧ l1*h=(m/u)*y ∧
      l2*x=(m/u)*f := by
  dsimp
  constructor
  · apply (mul_left_cancel₀ hk1)
    field_simp
    rw [hward, ←hpair]
    ring
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · field_simp
    calc l1 * k2 * y = m * y := by rw [hm2]
      _ = y * m := by ring
  · field_simp
    calc l2 * x * k1 = (k1*l2)*x := by ring
      _ = m*x := by rw [hm1]
      _ = x*m := by ring

#print axioms physical_model_derivatives
#print axioms frame_letter_normalization
end OriginalQuarter
