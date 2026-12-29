import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

/-- A row operator and its signed transpose, tested in one pairing. -/
structure Incidence (V W : Type*) (pair : V → W → ℝ) where
  motion : V → V
  adjoint : W → W
  rule : ∀ b w, pair (motion b) w = pair b (adjoint w)

variable {V W : Type*} {p : V → W → ℝ}

def raise (L : List (Incidence V W p)) (B : V) :=
  L.foldr (fun X b => X.motion b) B

def lower (L : List (Incidence V W p)) (f : W) :=
  L.foldl (fun w X => X.adjoint w) f

theorem transpose_all (L : List (Incidence V W p)) (B : V) (f : W) :
    p (raise L B) f = p B (lower L f) := by
  induction L generalizing f with
  | nil => rfl
  | cons X L ih =>
    change p (X.motion (raise L B)) f = p B (lower L (X.adjoint f))
    rw [X.rule, ih]

theorem transpose_swap (X Y : Incidence V W p) (B : V) (f : W)
    (h : Function.Commute X.motion Y.motion) :
    p B (X.adjoint (Y.adjoint f)) = p B (Y.adjoint (X.adjoint f)) := by
  simp only [← X.rule, ← Y.rule]
  rw [h B]

theorem missed_edge (X : Incidence V W p) (L : List (Incidence V W p)) (B : V) (f : W)
    (h : ∀ g, p (X.motion B) g = 0) : p B (X.adjoint (lower L f)) = 0 := by
  rw [← X.rule]
  exact h _

/-- The measured product derivative includes both orders of the
    two single hits. -/
theorem mixed_leibniz {A : Type*} [Ring A] (X Y : A →+ A)
    (hx : ∀ a b, X (a * b) = X a * b + a * X b)
    (hy : ∀ a b, Y (a * b) = Y a * b + a * Y b)
    (a b : A) :
    X (Y (a * b)) = X (Y a) * b + Y a * X b + X a * Y b + a * X (Y b) := by
  rw [hy, map_add, hx, hx]
  abel

/-- Transposing onto one factor of a product density would drop the first term. -/
theorem transpose_product {A : Type*} [CommRing A] (D : A →+ A) (J : A →+ ℝ)
    (deriv : ∀ a b, D (a * b) = D a * b + a * D b)
    (closed : ∀ a, J (D a) = 0) (b w f : A) :
    J (D b * (w * f)) = -(J (b * (D w * f)) + J (b * (w * D f))) := by
  have h := closed (b * (w * f))
  rw [deriv, deriv, mul_add b, map_add, map_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Mechanical sign check on the row identity before a second transpose. -/
theorem measured_sign (r t d m : ℝ) (h : r = -(d + m) * t) :
    r + t * m = -t * d := by
  rw [h]
  ring

#print axioms Overlap.GaugeIncidence.Incidence
#print axioms Overlap.GaugeIncidence.raise
#print axioms Overlap.GaugeIncidence.lower
#print axioms Overlap.GaugeIncidence.transpose_all
#print axioms Overlap.GaugeIncidence.transpose_swap
#print axioms Overlap.GaugeIncidence.missed_edge
#print axioms Overlap.GaugeIncidence.mixed_leibniz
#print axioms Overlap.GaugeIncidence.transpose_product
#print axioms Overlap.GaugeIncidence.measured_sign

end Overlap.GaugeIncidence
