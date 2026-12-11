import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06AxialBox136

/-- Counting cyclic shifts of one cut for any finite additive group. -/
theorem cutShiftCard {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : Finset G) (e : G) :
    (Finset.univ.filter (fun r : G => e-r ∈ B)).card = B.card := by
  apply Finset.card_nbij' (fun r : G => e-r) (fun b : G => e-b)
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro b hb
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa [sub_sub_cancel] using hb⟩
  · intro r _
    exact sub_sub_cancel e r
  · intro b _
    exact sub_sub_cancel e b

/-- The exact one-plaquette path swap, valid in a noncommutative group. -/
theorem swapQuotient {G : Type*} [Group G]
    (pr u v x y suffix : G) :
    (pr*u*v*suffix) * (pr*x*y*suffix)⁻¹ =
      pr * (u*v*(x*y)⁻¹) * pr⁻¹ := by
  simp only [mul_inv_rev, mul_assoc]
  group

/-- Successive noncommutative path differences telescope. -/
theorem telescopeQuotient {G : Type*} [Group G] (a b c : G) :
    (a*b⁻¹)*(b*c⁻¹)=a*c⁻¹ := by
  simp [mul_assoc]

/-- Width-one strip squared angle price; no independence is needed. -/
theorem stripSquare {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

/-- Cancellation of the trace and mean terms in the exact four-dimensional
Gaussian KL, prior to the log determinant. -/
theorem gaussianTraceMean (t : ℝ) (ht : 0 < t) :
    4*(t/(t+t^2/4)-1) + t^2/(t+t^2/4) = 0 := by
  have hs : 0 < t+t^2/4 := by positivity
  field_simp
  ring

/-- The rounded balance when x^3=B/A and x<=L<=2x. -/
theorem roundedBalance (A B x L : ℝ) (hA : 0 ≤ A)
    (hx : 0 < x) (hlo : x ≤ L) (hhi : L ≤ 2*x)
    (hB : B = A*x^3) :
    A*L^2+B/L ≤ 5*A*x^2 := by
  have hL : 0 < L := lt_of_lt_of_le hx hlo
  have hsq : L^2 ≤ (2*x)^2 := by
    exact sq_le_sq' (by linarith) hhi
  have hterm1 : A*L^2 ≤ 4*A*x^2 := by
    calc
      A*L^2 ≤ A*(2*x)^2 := mul_le_mul_of_nonneg_left hsq hA
      _ = 4*A*x^2 := by ring
  have hterm2 : B/L ≤ A*x^2 := by
    apply (div_le_iff₀ hL).mpr
    rw [hB]
    calc
      A*x^3 = (A*x^2)*x := by ring
      _ ≤ (A*x^2)*L := mul_le_mul_of_nonneg_left hlo (by positivity)
  linarith

theorem smallBalance (A B x : ℝ) (hA : 0 ≤ A) (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hB : B = A*x^3) : B ≤ A*x^2 := by
  rw [hB]
  calc
    A*x^3 = (A*x^2)*x := by ring
    _ ≤ (A*x^2)*1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
    _ = A*x^2 := mul_one _

#print axioms cutShiftCard
#print axioms swapQuotient
#print axioms telescopeQuotient
#print axioms stripSquare
#print axioms gaussianTraceMean
#print axioms roundedBalance
#print axioms smallBalance
end D06AxialBox136
