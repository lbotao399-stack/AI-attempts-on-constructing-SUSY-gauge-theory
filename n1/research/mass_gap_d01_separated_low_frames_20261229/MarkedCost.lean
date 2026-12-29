import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Separated
set_option maxHeartbeats 1000000

/-- Difference between the weighted array of children and evaluation
of the constant array at the parent site. -/
theorem parent_error {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (T : ι → E →L[ℝ] E) (v c : ι → E)
    (w : ι → ℝ) (u d r m h : ℝ)
    (H : ∀ i ∈ s, ‖T i‖ ≤ h) (D : ∀ i ∈ s, ‖v i - w i • c i‖ ≤ d)
    (R : ∀ i ∈ s, |w i - u| ≤ r) (M : ∀ i ∈ s, ‖c i‖ ≤ m) :
    ‖(∑ i ∈ s, T i (v i)) - u • (∑ i ∈ s, T i (c i))‖ ≤
      (s.card : ℝ) * (h * (d + r*m)) := by
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← map_smul, ← map_sub]
  refine ((T i).le_of_opNorm_le (H i hi) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (H i hi))
  have e := norm_add_le (v i - w i • c i) ((w i - u) • c i)
  rw [show v i - w i • c i + (w i - u) • c i = v i - u • c i by
    rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs] at e
  exact e.trans (add_le_add (D i hi) (mul_le_mul (R i hi) (M i hi)
    (norm_nonneg _) ((abs_nonneg _).trans (R i hi))))

/-- A bound for the rescaled recurrence at arbitrary depth, without
raising the source polynomial to the number of scales. -/
theorem uniform_recursion (g : ℕ → ℝ) (p z C : ℝ) (n : ℕ)
    (hn : g 0 ≤ C) (hz : 0 ≤ z) (hp : p ≤ (1-z)*C)
    (step : ∀ i < n, g (i+1) ≤ z * g i + p) : g n ≤ C := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    have b := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have h := mul_le_mul_of_nonneg_left b hz
    linarith [step n (Nat.lt_succ_self n)]

/-- The numerical profile error is propagated with one fewer power of
L than its mesh-square bound. -/
theorem mesh_step {a L K X S d f : ℝ} (hl : 0 < L) (hk : 0 ≤ K)
    (h : d ≤ S * a^2) (u : f ≤ K*L*d + X*(L*a)^2)
    (slack : K*S+L*X ≤ L*S) : f ≤ S * (L*a)^2 := by
  have z := mul_le_mul_of_nonneg_left h (mul_nonneg hk hl.le)
  have t := mul_le_mul_of_nonneg_right slack (mul_nonneg hl.le (sq_nonneg a))
  linarith only [u,z,t]

/-- A point count with R available positive lines cannot fill each
of R+1 disjoint shells. Ties are represented by the same shell. -/
theorem empty_shell {ι : Type} (s : Finset ι)
    (R : ℕ) (cap : s.card ≤ R) (band : ι → ℕ) :
    ∃ j < R+1, ∀ i ∈ s, band i ≠ j := by
  by_contra! h
  have hh : Finset.range (R+1) ⊆ s.image band := by
    intro j hj
    obtain ⟨i,hi,ti⟩ := h j (Finset.mem_range.mp hj)
    exact Finset.mem_image.mpr ⟨i,hi,ti⟩
  have t := (Finset.card_le_card hh).trans (Finset.card_image_le.trans cap)
  rw [Finset.card_range] at t
  exact (Nat.not_succ_le_self R) t

#print axioms Overlap.Separated.parent_error
#print axioms Overlap.Separated.uniform_recursion
#print axioms Overlap.Separated.mesh_step
#print axioms Overlap.Separated.empty_shell

end Overlap.Separated
