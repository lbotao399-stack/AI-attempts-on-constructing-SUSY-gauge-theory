import Std

/-!
# Exact scalar algebra for the dense gauge-orbit budget

Lean 4.19.0, Std. The secant calculation is given in
common-denominator integer coordinates. The hyperbolic width estimates are
proved for *every* truncated even Taylor sum at nonnegative rational radii.
The limit and real-radius extension, and the identification of the genuine
Haar/Pfaffian integral with the convex log-partition, use the written proof.

See `actual_dense_orbit_variation.md` for the actual star measure.
-/

namespace ActualGaugeOrbitBudget

/-- With extrapolation ratio p/q, let f0, f1, f2 denote the three
ordinates after clearing a common ordinate denominator. The convex
chord inequality at the internal point gives the extrapolated fee. -/
theorem convexSecantFee (p q f0 f1 f2 fee : Int) (hc : q ≤ p)
    (chord : p*f1 ≤ (p-q)*f0 + q*f2) (paid : fee ≤ f1-f0) :
    (p-q)*fee ≤ q*(f2-f1) := by
  have h := Int.mul_le_mul_of_nonneg_left paid (show 0 ≤ p-q by omega)
  simp only [Int.sub_mul, Int.mul_sub] at chord h ⊢
  omega

/-- The loss paid once per site appears inside the same secant lower bound. -/
theorem denseSecantLower (p q f0 f1 f2 sites fee : Int) (hc : q ≤ p)
    (chord : p*f1 ≤ (p-q)*f0 + q*f2) (paid : sites*fee ≤ f1-f0) :
    (p-q)*(sites*fee) ≤ q*(f2-f1) :=
  convexSecantFee p q f0 f1 f2 (sites*fee) hc chord paid

/-- Nonnegative fraction, represented without normalization. All analytic
uses below have positive denominator. Comparisons are crossed products. -/
structure Frac where
  numerator : Nat
  denominator : Nat

def noMore (x y : Frac) : Prop :=
  x.numerator * y.denominator ≤ y.numerator * x.denominator

/-- One Horner stage: return 1 + (x/m) times the next fraction. -/
def stage (x m : Nat) (tail : Frac) : Frac :=
  ⟨m*tail.denominator + x*tail.numerator, m*tail.denominator⟩

/-- A larger partial denominator and smaller partial numerator lower the
continued Taylor tail. This proof never needs to divide by a difference. -/
theorem stageMonotone {x y m k : Nat} {u v : Frac}
    (xy : x ≤ y) (km : k ≤ m) (uv : noMore u v) :
    noMore (stage x m u) (stage y k v) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul xy km) uv
  simp only [noMore, stage, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] at h ⊢
  omega

/-- Moving one place along the even factorial contributes
(2j+1)(2j+2). The squared argument denominator q^2 is kept at each stage. -/
def factor (j q : Nat) : Nat := ((2*j+1)*(2*j+2))*(q*q)

theorem factorMonotone {i j : Nat} (h : i ≤ j) (q : Nat) :
    factor i q ≤ factor j q := by
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))

/-- At j=0 this fraction equals sum_{i=0}^n (a/q)^(2i)/(2i)! for q>0.
In general the coefficient denominator (2i)! is replaced by
(2j+1)(2j+2)...(2j+2i). -/
def evenTaylor (a q : Nat) : Nat → Nat → Frac
  | 0, _ => ⟨1,1⟩
  | n+1, j => stage (a*a) (factor j q) (evenTaylor a q n (j+1))

theorem positiveDenominator {q : Nat} (hq : 0 < q) (a n j : Nat) :
    0 < (evenTaylor a q n j).denominator := by
  induction n generalizing j with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    apply Nat.mul_pos _ (ih (j+1))
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos hq hq)

theorem atLeastOne (a q n j : Nat) :
    (evenTaylor a q n j).denominator ≤ (evenTaylor a q n j).numerator := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.le_add_right _ _

/-- This compares every Taylor tail, also when either radius is zero. -/
theorem tailMonotone {a b : Nat} (ab : a ≤ b) (q n : Nat) {i j : Nat}
    (ij : i ≤ j) : noMore (evenTaylor a q n j) (evenTaylor b q n i) := by
  induction n generalizing i j with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact stageMonotone (Nat.mul_le_mul ab ab) (factorMonotone ij q)
      (ih (Nat.succ_le_succ ij))

/-- Twice the excess at order n+1, divided by (a/q)^2 without actual
division, equals the shifted Taylor tail at j=1. -/
theorem firstCorrection (a q n : Nat) :
    (evenTaylor a q (n+1) 0).numerator - (evenTaylor a q (n+1) 0).denominator =
      a*a*(evenTaylor a q n 1).numerator := by
  simp only [evenTaylor, stage, Nat.zero_add]
  omega

/-- With C_n the partial cosh series at r=a/q and R=b/q (q>0),
r^2/2 ≤ C_(n+1)(r)-1 ≤ r^2 C_n(R)/2. The result uses integer
numerators and positive common factors throughout. -/
theorem coshQuadraticTruncation {a b : Nat} (ab : a ≤ b) (q n : Nat) :
    let p := evenTaylor a q (n+1) 0
    let u := evenTaylor a q n 1
    let v := evenTaylor b q n 0
    (a*a)*u.denominator ≤ p.numerator-p.denominator ∧
      (p.numerator-p.denominator)*v.denominator ≤ (a*a)*v.numerator*u.denominator := by
  dsimp only
  rw [firstCorrection]
  constructor
  · exact Nat.mul_le_mul_left _ (atLeastOne a q n 1)
  · have h := Nat.mul_le_mul_left (a*a) (tailMonotone ab q n (i:=0) (j:=1) (by omega))
    simpa only [noMore, Nat.mul_assoc] using h

/-- The edge cost when both endpoints are gauged. After summing over an
8-regular graph each squared site radius occurs eight times on the right. -/
theorem edgeSquare (a b : Nat) :
    (a+b)*(a+b) ≤ 2*(a*a+b*b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, hd⟩ := Nat.le.dest h
    subst b
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d a]
    omega
  · obtain ⟨d, hd⟩ := Nat.le.dest h
    subst a
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d b]
    omega

def edgeCost (edge : Nat × Nat) : Nat := (edge.1+edge.2)*(edge.1+edge.2)
def endsCost (edge : Nat × Nat) : Nat := edge.1*edge.1+edge.2*edge.2

theorem graphBudget (edges : List (Nat × Nat)) :
    (edges.map edgeCost).sum ≤ 2*(edges.map endsCost).sum := by
  induction edges with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have h := edgeSquare e.1 e.2
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mul_add]
    exact Nat.add_le_add h ih

#print axioms convexSecantFee
#print axioms denseSecantLower
#print axioms stageMonotone
#print axioms factorMonotone
#print axioms positiveDenominator
#print axioms atLeastOne
#print axioms tailMonotone
#print axioms firstCorrection
#print axioms coshQuadraticTruncation
#print axioms edgeSquare
#print axioms graphBudget

end ActualGaugeOrbitBudget
