import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! R97 finite and algebraic helpers. The analytic estimates for the Wilson
symbol, random gauge fields, Haar scores and the continuum are not axioms
or claimed theorems of this file. -/
namespace D06R97

/-- Ordered sum a^i * d * b^k, i+k=n-1. -/
def orderedSum {R : Type*} [Ring R] (a b d : R) : ℕ → R
  | 0 => 0
  | n+1 => a^n*d + orderedSum a b d n*b

theorem powerDifference {R : Type*} [Ring R] (a b : R) (n : ℕ) :
    a^n-b^n=orderedSum a b (a-b) n := by
  induction n with
  | zero => simp [orderedSum]
  | succ n ih =>
    rw [orderedSum, ← ih, pow_succ, pow_succ]
    noncomm_ring

theorem orderedDuhamel {R : Type*} [Ring R] (a b h k : R) (n : ℕ) :
    a^n*h-b^n*k=a^n*(h-k)+orderedSum a b (a-b) n*k := by
  rw [← powerDifference]
  noncomm_ring

theorem insertDifference {R : Type*} [Ring R] (h k : R) :
    h^2-k^2 = h*(h-k)+(h-k)*k := by noncomm_ring

/-- In the second Duhamel family k commutes with its own free heat step,
not with interacting d or a. -/
theorem freeRightOrder {R : Type*} [Ring R] (a b h k d : R)
    (hb : b*k=k*b) :
    a*(h*d+d*k)*b*k = a*h*d*b*k + a*d*b*k^2 := by
  calc
    _ = a*h*d*b*k+a*d*(k*b)*k := by noncomm_ring
    _ = _ := by rw [← hb]; noncomm_ring

def truncated {R : Type*} [Ring R] (a g : R) : ℕ → R
  | 0 => 0
  | n+1 => g+a*truncated a g n

theorem exactTruncation {R : Type*} [Ring R] (a g z : R) (hz : z=g+a*z) (n : ℕ) :
    z=truncated a g n + a^n*z := by
  induction n with
  | zero => simp [truncated]
  | succ n ih =>
    calc
      z = g+a*z := hz
      _ = g+a*(truncated a g n+a^n*z) := congrArg (fun x => g+a*x) ih
      _ = _ := by rw [truncated, pow_succ']; noncomm_ring

/-- Four completed Born insertions followed by the unexpanded fifth, with
no inverse of the actual operator at real zero and no convergence assumption. -/
theorem fourthBorn {R : Type*} [Ring R] (g d z : R) (hz : z=g-g*d*z) :
    z=g-(g*d)*g+(g*d)^2*g-(g*d)^3*g+(g*d)^4*g-(g*d)^5*z := by
  have he : z=g+(-(g*d))*z := by
    calc
      _ = _ := hz
      _ = _ := by noncomm_ring
  calc
    _ = _ := exactTruncation (-(g*d)) g z he 5
    _ = _ := by norm_num [truncated]; noncomm_ring

/-- Weighted Cauchy with a strictly positive square-root weight supplied
by the application. Squared form avoids any unwarranted sign assumption on f. -/
theorem weightedCS {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, w i ≠ 0) :
    (∑ i ∈ s, f i)^2 ≤ (∑ i ∈ s, (w i)⁻¹^2)*(∑ i ∈ s, (w i*f i)^2) := by
  have hsum : (∑ i ∈ s, f i)=(∑ i ∈ s, (w i)⁻¹*(w i*f i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, inv_mul_cancel₀ (hw i hi), one_mul]
  rw [hsum]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem derivativePower (b l lin : ℤ) (h : 2*l-lin ≤ b) :
    2*l-lin-1-2 ≤ b-3 := by linarith

theorem weightedPower : (2:ℚ) + (-3) = -1 := by norm_num

theorem polynomialPowers (κ : ℚ) (hκ : κ < 1/5) :
    κ-1/4 < κ/2-1/10 ∧ κ/2-1/8 < κ/2-1/10 ∧
    κ/2 + 2*(1/5) -1/2=κ/2-1/10 ∧ κ/2-1/10<0 := by
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

theorem rationalPowers (g : ℚ) (hg : g < 1/8) :
    -1/2+3*g < -1/8+g ∧ -1+5*g < -1/8+g ∧
    -3/2+(41/4)*g < -1/8+g ∧ -1/2+(9/4)*g<0 ∧ -1/8+g<0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The r^3, r^5 bounds from the two Riesz convolutions (dimension four). -/
theorem convolutionPowers :
    (2+3-4:ℚ)=1 ∧ (5/2+3-4:ℚ)=3/2 ∧
    (4-1:ℚ)=3 ∧ (4+(4-3):ℚ)=5 ∧ 4+(25/4:ℚ)=41/4 := by norm_num

/-- The fifth remainder and the low spectral complement are not covariance
addbacks. This identity only expands an explicitly subtracted score. -/
theorem scoreAddback (x y a b : ℝ) :
    x*y - (x-a)*(y-b) = x*b + a*y - a*b := by ring

#print axioms powerDifference
#print axioms orderedDuhamel
#print axioms insertDifference
#print axioms freeRightOrder
#print axioms exactTruncation
#print axioms fourthBorn
#print axioms weightedCS
#print axioms derivativePower
#print axioms weightedPower
#print axioms polynomialPowers
#print axioms rationalPowers
#print axioms convolutionPowers
#print axioms scoreAddback
end D06R97
