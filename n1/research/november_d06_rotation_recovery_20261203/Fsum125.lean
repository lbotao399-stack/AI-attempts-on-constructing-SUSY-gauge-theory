import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06R125Fsum

/-- Antisymmetrize the complete decomposition, not a selected order or tie-breaking rule. -/
theorem projected_split {v p e d l vr pr er dr lr : ℝ}
    (h : v = p+e+d+l) (hr : vr = pr+er+dr+lr) (hv : vr = -v) :
    v = (p-pr)/2 + (e-er)/2 + (d-dr)/2 + (l-lr)/2 := by linarith

/-- Reflection of the spatial directed lower-bond difference interchanges its two summands. -/
theorem reflect_anticommutator {A : Type*} [Ring A] (F B H : A) :
    (F-B)*H + H*(F-B) = -((B-F)*H+H*(B-F)) := by noncomm_ring

/-- Positive zero bin and odd separated slabs price the full absolute clock sum;
the number of unresolved near contacts can grow with the inverse temperature. -/
theorem clock_budget {ι : Type*} (s l : Finset ι) (a : ι → ℝ) (m : ℝ)
    (hn : ∀ i ∈ s, |a i| ≤ m) (hf : ∀ i ∈ l, a i ≤ 0)
    (hz : 0 ≤ (∑ i ∈ s, a i) + ∑ i ∈ l, a i) :
    (∑ i ∈ s, |a i|) + ∑ i ∈ l, |a i| ≤ 2 * (s.card : ℝ) * m := by
  have h1 : (∑ i ∈ s, |a i|) ≤ (s.card : ℝ)*m := by
    calc
      _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hn
      _ = _ := by simp
  have h2 : (∑ i ∈ s,a i) ≤ ∑ i ∈ s, |a i| :=
    Finset.sum_le_sum fun i _ => le_abs_self _
  have h3 : (∑ i ∈ l, |a i|) = -(∑ i ∈ l, a i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (hf i hi)
  linarith

/-- Integrate the one-axis envelope over its thin band and arbitrarily many other modes. -/
theorem slice_gain {ι κ : Type*} (short : Finset ι) (other : Finset κ)
    (F : ι → κ → ℝ) (C : ℝ) (mean : κ → ℝ)
    (h : ∀ i ∈ short, ∀ j ∈ other, F i j ≤ C * mean j) :
    (∑ i ∈ short, ∑ j ∈ other, F i j) ≤ (short.card : ℝ)*C*(∑ j ∈ other, mean j) := by
  calc
    _ ≤ ∑ _i ∈ short, ∑ j ∈ other, C * mean j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum (fun j hj => h i hi j hj)
    _ = _ := by simp [← Finset.mul_sum, mul_assoc]

/-- A true signed covariance bounded below by its direct Wick remainder is priced
by a positive shift of the size of that same remainder. -/
theorem abs_shift {H M : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H+M) :
    |H| ≤ (H+M)+M := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Use the independent retained, effective and innovation estimates on one real group;
the unrestricted short-contact shift is not multiplied by just one spatial width. -/
theorem assemble {A P E J C w ε : ℝ} (h0 : A ≤ 2*(P + E + J))
    (hp : P ≤ C*w^3) (he : E ≤ C*w*ε^2) (hj : J ≤ C*w^3) :
    A ≤ 4*C*w^3 + 2*C*w*ε^2 := by linarith

/-- Physical-rate window: the squared small mark need only cost two extra widths. -/
theorem physical_window {w t : ℝ} (hw : 0 ≤ w) (ht : t ≤ w^2) :
    w^3 + w*t ≤ 2*w^3 := by
  have h := mul_le_mul_of_nonneg_left ht hw
  nlinarith

/-- On a single periodic orbit the paired first difference is really the two adjacent
correlations, not twice a single orientation without symmetry. -/
theorem local_polar_difference (a b c d : ℝ) :
    (a-b)*(c-d) = a*c+b*d-a*d-b*c := by ring

#print axioms projected_split
#print axioms reflect_anticommutator
#print axioms clock_budget
#print axioms slice_gain
#print axioms abs_shift
#print axioms assemble
#print axioms physical_window
#print axioms local_polar_difference
end D06R125Fsum
