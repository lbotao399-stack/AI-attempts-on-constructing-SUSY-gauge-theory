import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite algebra/ratio checks for the exact positive sector and localized
add-site partition proof. The physical Hessian, Neumann and conditional
measure arguments remain source-pinned analytic work. -/
namespace CleanSectorPuncturedPotential
open scoped BigOperators

/-- The weighted Neumann factor β^-1 pays the two force gradients
of sizes Cβ and Cβ exp(-κd). -/
theorem force_response_payment (β κ C d : ℝ) (hb : 0 < β) (hκ : 0 < κ) :
    (4/(β*κ))*(C*β)*(C*β*Real.exp (-d)) =
      (4*C*C/κ)*β*Real.exp (-d) := by
  field_simp [ne_of_gt hb,ne_of_gt hκ]


/-- A normalized positive ratio comparison retains both exact
partition integrals; no lower absolute normalization required. -/
theorem log_ratio_comparison (Z W δ : ℝ) (hZ : 0 < Z) (hW : 0 < W)
    (h1 : Z ≤ Real.exp δ*W) (h2 : W ≤ Real.exp δ*Z) :
    |Real.log Z-Real.log W| ≤ δ := by
  apply abs_le.mpr
  have a := Real.log_le_log hZ h1
  have b := Real.log_le_log hW h2
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hW),Real.log_exp] at a
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ),Real.log_exp] at b
  exact ⟨by linarith,by linarith⟩

/-- Difference of two localized add-site increments inherits the sum
of their independent comparison tails. -/
theorem radial_difference (L Lr Ls a b : ℝ)
    (hr : |L-Lr| ≤ a) (hs : |L-Ls| ≤ b) : |Lr-Ls| ≤ a+b := by
  calc
    _ = |(L-Ls)-(L-Lr)| := by congr 1; ring
    _ ≤ |L-Ls|+|L-Lr| := abs_sub _ _
    _ ≤ b+a := add_le_add hs hr
    _ = _ := by ring

/-- Finite telescoping gives exact total relative log normalization. -/
theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1)-f i) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- Positive exact sector lookup: sum over the sole matching label;
no sector probability appears as a denominator in this identity. -/
theorem sector_partition {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (actual : ι) (h : actual ∈ S) (v : ℝ) :
    ∑ t ∈ S, (if t=actual then v else 0) = v := by
  rw [Finset.sum_eq_single actual]
  · simp
  · intro b _ hne; simp [hne]
  · intro hn; exact False.elim (hn h)

/-- Native cover capacity: a full ball with V sites requires at least
V/Bcap balls; diameter decay cannot imply a volume-cover weight. -/
theorem cover_capacity (V cap count : ℝ) (hc : 0 < cap) (h : V ≤ count*cap) :
    V/cap ≤ count := by
  exact (div_le_iff₀ hc).2 h

/-- Enlarging two payoff supports by radii r,s loses at most their
sum from the original separation. -/
theorem radius_distance_payment (ξ d r s q : ℝ) (hξ : 0 ≤ ξ)
    (h : d-r-s ≤ q) :
    Real.exp (-ξ*q) ≤ Real.exp (-ξ*d)*Real.exp (ξ*(r+s)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hξ (sub_nonneg.mpr h)]

#print axioms force_response_payment
#print axioms log_ratio_comparison
#print axioms radial_difference
#print axioms telescope
#print axioms sector_partition
#print axioms cover_capacity
#print axioms radius_distance_payment
end CleanSectorPuncturedPotential
