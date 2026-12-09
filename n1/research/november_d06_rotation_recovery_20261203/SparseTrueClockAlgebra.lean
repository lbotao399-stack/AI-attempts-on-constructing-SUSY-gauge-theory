import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite algebra for the R102 sparse physical clock reduction. Hypotheses on
actual Wilson transfer, analytic disks, Schwartz weights, and cutoff-uniform
constants are not claimed here. -/
namespace D06SparseTrueClock
open Finset

/-- Signed/complex chart weights push through any finite interpolation matrix.
No positivity of cardinals or Fourier test weights is used. -/
theorem signedBudget {X U : Type*} (xs : Finset X) (us : Finset U)
    (w : X → ℂ) (K : X → U → ℂ) (D : ℝ)
    (hD : ∀ x ∈ xs, ∑ u ∈ us, ‖K x u‖ ≤ D) :
    ∑ u ∈ us, ‖∑ x ∈ xs, w x * K x u‖ ≤ (∑ x ∈ xs, ‖w x‖)*D := by
  calc
    _ ≤ ∑ u ∈ us, ∑ x ∈ xs, ‖w x * K x u‖ :=
      Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ = ∑ x ∈ xs, ‖w x‖*(∑ u ∈ us, ‖K x u‖) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, norm_mul]
    _ ≤ ∑ x ∈ xs, ‖w x‖*D := Finset.sum_le_sum
      (fun x hx => mul_le_mul_of_nonneg_left (hD x hx) (norm_nonneg _))
    _ = _ := by rw [Finset.sum_mul]

/-- Row l1 stability for a single product step, hence iteratively for all four
axes; the input row bounds may differ by coordinate. -/
theorem tensorRow {X U : Type*} (xs : Finset X) (us : Finset U)
    (f : X → ℂ) (g : U → ℂ) (A B : ℝ)
    (hA : ∑ x ∈ xs, ‖f x‖ ≤ A) (hB : ∑ u ∈ us, ‖g u‖ ≤ B) :
    ∑ x ∈ xs, ∑ u ∈ us, ‖f x * g u‖ ≤ A * B := by
  simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul hA hB (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    ((Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hA)

/-- Exactness on the comparison polynomial at true nodes, plus its uniform
error at the evaluation point and nodes, implies the one-panel estimate.
The polynomial itself need not be an analytic continuation of the input. -/
theorem panelError {U : Type*} (us : Finset U) (l f g : U → ℂ)
    (fx gx : ℂ) (D e : ℝ) (he : 0 ≤ e)
    (hE : ‖fx-gx‖ ≤ e) (hn : ∀ j ∈ us, ‖f j-g j‖ ≤ e)
    (hD : ∑ j ∈ us, ‖l j‖ ≤ D) (hex : gx = ∑ j ∈ us, l j*g j) :
    ‖fx - ∑ j ∈ us, l j*f j‖ ≤ (1+D)*e := by
  have hid : fx - ∑ j ∈ us, l j*f j =
      (fx-gx) - ∑ j ∈ us, l j*(f j-g j) := by
    rw [hex]
    simp only [mul_sub, Finset.sum_sub_distrib]
    abel
  have hsum : ‖∑ j ∈ us, l j*(f j-g j)‖ ≤ D*e := by
    calc
      _ ≤ ∑ j ∈ us, ‖l j*(f j-g j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ us, ‖l j‖*e := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hn j hj) (norm_nonneg _)
      _ = (∑ j ∈ us, ‖l j‖)*e := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hD he
  rw [hid]
  exact (norm_sub_le _ _).trans (by linarith only [hE,hsum])

/-- One forward oriented atom of transfer and its strictly reversed partner.
Positive eigenvalues lo <= hi and any integer observation at t + s = N.
This split carries the original thermal weight; diagonal multiplicity is NOT
deduced from this identity, since ties have only one forward summand. -/
theorem pairTerm (hi lo : ℝ) (hhi : hi ≠ 0) (t s : ℕ) :
    hi^s*lo^t = hi^(t+s)*(lo/hi)^t ∧
    lo^s*hi^t = hi^(t+s)*(lo/hi)^s := by
  simp only [pow_add, div_pow]
  constructor <;> field_simp

/-- Forward tie is constant; a strict backward indicator avoids duplicating it. -/
theorem tiedTerm (t s : ℕ) (w : ℝ) :
    w*(1:ℝ)^t + (if (0:ℝ)<0 then w*(1:ℝ)^s else 0) = w := by simp

/-- Any positive finite spectral bin beyond H has this forward exponential
bound. Apply with u=t and u=N-t; the latter is not free to be replaced by t
unless it too lies beyond the lower separation d. -/
theorem oneArcTail {I : Type*} (S : Finset I) (m h : I → ℝ)
    (u d H B : ℝ) (hd : 0 ≤ d) (hu : d ≤ u) (hH : 0 ≤ H)
    (hm : ∀ i ∈ S, 0 ≤ m i) (hh : ∀ i ∈ S, H ≤ h i)
    (hs : ∑ i ∈ S, m i ≤ B) :
    ∑ i ∈ S, Real.exp (-(u*h i))*m i ≤ Real.exp (-(d*H))*B := by
  calc
    _ ≤ ∑ i ∈ S, Real.exp (-(d*H))*m i := by
      apply Finset.sum_le_sum
      intro i hi'
      apply mul_le_mul_of_nonneg_right _ (hm i hi')
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul hu (hh i hi') hH (hd.trans hu))
    _ = Real.exp (-(d*H)) * (∑ i ∈ S, m i) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

/-- Physical weighted error at the maximal shell; shell sum uses the
geometric b^5 series, not number of grid sites. -/
theorem shellPrice (a B : ℝ) (ha : a ≠ 0) :
    (1/a^2)*(B/a)*(a*(B/a))^4 = B^5/a^3 := by field_simp

theorem geometricShell (b : ℝ) : (2*b)^5-b^5=31*b^5 := by ring

/-- If n, panel count per spatial axis, and number of shells all scale as L,
there are eight logarithmic powers total, not a new p-dependent exponent. -/
theorem totalCount (L : ℕ) : L*(L*(L*L)^3)=L^8 := by ring

theorem telescopeBudget (n : ℝ) (hn : 0 ≤ n) :
    (1+n+n^2+n^3)*(n+1) ≤ (n+1)^4 := by
  nlinarith only [sq_nonneg n, pow_nonneg hn 3, hn]

#print axioms signedBudget
#print axioms tensorRow
#print axioms panelError
#print axioms pairTerm
#print axioms tiedTerm
#print axioms oneArcTail
#print axioms shellPrice
#print axioms geometricShell
#print axioms totalCount
#print axioms telescopeBudget
end D06SparseTrueClock
