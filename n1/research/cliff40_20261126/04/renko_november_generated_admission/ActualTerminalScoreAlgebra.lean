import Std

/-!
Finite algebra for the observed first and ordered second derivatives of
a normalized terminal-history coefficient. The variables in the first
section are signed moments in cleared-denominator integer arithmetic.
The companion written argument handles Haar integration, positivity and
operator norms. The last section verifies the dimension-independent
fourth-moment budget under the independent centered-dice recursion.
-/

namespace ActualTerminalScoreAlgebra

/-- A first derivative numerator for N/D, with denominator D². -/
def firstNumerator (d n dh nh : Int) : Int := d * nh - n * dh

/-- The numerator for the ordered second derivative, with denominator D³.
The mixed jets dkh and nkh include the derivative of the h-score itself. -/
def secondNumerator (d n dh dk dkh nh nk nkh : Int) : Int :=
  d*d*nkh - d*n*dkh - d*dk*nh - d*dh*nk + 2*n*dh*dk

private theorem twiceInt (x : Int) : 2 * x = x + x := by omega

private theorem intTwice (x : Int) : x * 2 = x + x := by omega

local macro "polynomial" : tactic =>
  `(tactic| (simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      twiceInt, intTwice, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at * <;> omega))

/-- Clearing the ordered mixed product rule N = D a gives the Hessian
numerator. No inverse is used in the certificate; the normalized
interpretation in the paper uses its strictly positive denominator. -/
theorem mixedProductRule (d n dh dk dkh nh nk nkh : Int) :
    secondNumerator d n dh dk dkh nh nk nkh +
      d*n*dkh + dh*firstNumerator d n dk nk + dk*firstNumerator d n dh nh =
        d*d*nkh := by
  unfold secondNumerator firstNumerator
  polynomial

/-- At one target and its actual conditional law, h and k denote the mean
scores. The centered third moment plus the score-derivative covariance
reconstructs the differentiated, normalized product. The independent
variables model arbitrary signed moments, including contacts. -/
theorem centeredHessian
    (a h k ah ak hk ahk j aj : Int) :
    ((ahk - a*hk - h*ak - k*ah + 2*a*h*k) + (aj - a*j)) +
      a*(hk+j) + h*(ak-a*k) + k*(ah-a*h) = ahk+aj := by
  polynomial

/-- Pointwise expansion underlies the first centered summand. Taking its
conditional mean sets x,y,z to their respective moments a,h,k. -/
theorem centeredIntegrand (x a y h z k : Int) :
    (x-a)*(y-h)*(z-k) =
      x*y*z - x*y*k - x*h*z + x*h*k -
      a*y*z + a*y*k + a*h*z - a*h*k := by
  polynomial

/-- The difference between the two orders is exactly the centered difference
of the two score-derivative insertions. Product-of-score terms cancel. -/
theorem orderedCommutator
    (d n dh dk nkh nkj dkh dkj nh nk : Int) :
    secondNumerator d n dh dk dkh nh nk nkh -
      secondNumerator d n dk dh dkj nk nh nkj =
      d * firstNumerator d n (dkh-dkj) (nkh-nkj) := by
  unfold secondNumerator firstNumerator
  polynomial

/-- Homogeneous upper bounds for the variance and fourth moment. Each
incoming pair consists of the independent centered die's moments and
its nonnegative variance budget (possibly larger than its variance). -/
structure MomentBudget where
  variance : Nat
  fourth : Nat
  budget : Nat

def MomentBudget.valid (x : MomentBudget) : Prop :=
  x.variance ≤ x.budget ∧ x.fourth ≤ 3*x.budget*x.budget

def MomentBudget.append (x y : MomentBudget) : MomentBudget :=
  ⟨x.variance + y.variance,
   x.fourth + 6*x.variance*y.variance + y.fourth,
   x.budget + y.budget⟩

/-- Independent centered sums have the displayed second/fourth moment
recursion; their fourth moment keeps the same constant three. -/
theorem appendValid {x y : MomentBudget} (hx : x.valid) (hy : y.valid) :
    (x.append y).valid := by
  obtain ⟨hxv,hx4⟩ := hx
  obtain ⟨hyv,hy4⟩ := hy
  change x.variance + y.variance ≤ x.budget + y.budget ∧
    x.fourth + 6*x.variance*y.variance + y.fourth ≤
      3*(x.budget+y.budget)*(x.budget+y.budget)
  constructor
  · exact Nat.add_le_add hxv hyv
  · have hxy := Nat.mul_le_mul hxv hyv
    rw [Nat.mul_assoc]
    have h6 := Nat.mul_le_mul_left 6 hxy
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_comm y.budget x.budget] at *
    omega

def combine : List MomentBudget → MomentBudget
  | [] => ⟨0,0,0⟩
  | h :: t => h.append (combine t)

/-- No factor counting the number of links enters the fourth-moment fee. -/
theorem allDiceValid (dice : List MomentBudget)
    (h : ∀ x ∈ dice, x.valid) : (combine dice).valid := by
  induction dice with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons x xs ih =>
    exact appendValid (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

#print axioms mixedProductRule
#print axioms centeredHessian
#print axioms centeredIntegrand
#print axioms orderedCommutator
#print axioms appendValid
#print axioms allDiceValid

end ActualTerminalScoreAlgebra
