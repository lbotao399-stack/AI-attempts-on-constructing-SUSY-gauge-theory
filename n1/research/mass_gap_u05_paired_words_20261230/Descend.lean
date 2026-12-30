import PairedWords.OpWord
import TwistedVacuum.Agreement

/-! The column telescope on the actual sequence of distinct level spaces. Norm-one maps do not multiply the errors. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
variable {M ε : ℝ} {t N : ℕ} {u : ℕ → ℕ → ℝ}

abbrev Substitutions (E : ℕ → Type) [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)] :=
  ∀ j, E (j+1) →L[ℂ] E j

def descend (T : Substitutions E) : (t : ℕ) → E t →L[ℂ] E 0
  | 0 => ContinuousLinearMap.id ℂ _
  | t + 1 => (descend T t).comp (T t)

theorem down_bound {T S : Substitutions E} {r : ℕ → ℝ}
    (h : ∀ j < t, Within 1 (r j) (T j) (S j)) :
    Within 1 (∑ j ∈ Finset.range t, r j) (descend T t) (descend S t) := by
  induction t with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,descend,descend]
    exact Within.same ContinuousLinearMap.norm_id_le
  | succ t ih =>
    have hd := (ih (fun j hj => h j (by omega))).comp (h t (by omega))
    simpa only [one_mul,mul_one,descend,Finset.sum_range_succ] using hd

theorem feedback_lower (h : Feedback u) (ht : t ≤ N) {s : ℕ} (hs : s ≤ t) :
    u s N ≤ allowance t N := by
  apply (h.rate s N (hs.trans ht)).trans
  unfold allowance
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.sub_le_sub_left hs N)) (by norm_num)

theorem price_sum {b : ℕ → ℝ} {r : ℕ → ℝ} (h : Feedback u)
    (ht : t ≤ N) (hb : ∀ j < t, 0 ≤ b j) (hs : ∑ j ∈ Finset.range t, b j ≤ M)
    (hr : ∀ j < t, r j ≤ b j * u (j+1) N) :
    ∑ j ∈ Finset.range t, r j ≤ M * allowance t N := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (show 0 ≤ allowance t N by
    unfold allowance; positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact (hr j hj').trans (mul_le_mul_of_nonneg_left (feedback_lower h ht hj') (hb j hj'))

#print axioms PairedWords.Substitutions
#print axioms PairedWords.descend
#print axioms PairedWords.down_bound
#print axioms PairedWords.feedback_lower
#print axioms PairedWords.price_sum

end PairedWords
end
