import OriginalActualLocalGaugeComparison851

noncomputable section
namespace XuGap.ActualLocalGaugeComparison851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01

theorem all_localTerms_mem_coeff {n : ℕ} (x : Site n) (r : SU2) :
    ∀ t ∈ localTerms x r, ‖t.1‖ ≤ (Nat.factorial 12 : ℝ) := by
  intro t ht
  unfold localTerms at ht
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
  exact localTerm_coeff x r k

theorem all_localTerms_mem_word {n : ℕ} (x : Site n) (r : SU2) :
    ∀ t ∈ localTerms x r, t.2.length ≤ 48 := by
  intro t ht
  unfold localTerms at ht
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
  exact localTerm_length x r k

theorem localTerms_absCoefficientTotal {n : ℕ} (x : Site n) (r : SU2) :
    ((localTerms x r).map (fun t => ‖t.1‖)).sum ≤
      (8^12 : ℝ) * (Nat.factorial 12 : ℝ) := by
  have aux : ∀ ts : List (Term n),
      (∀ t ∈ ts, ‖t.1‖ ≤ (Nat.factorial 12 : ℝ)) →
      (ts.map (fun t => ‖t.1‖)).sum ≤ (ts.length : ℝ) * (Nat.factorial 12 : ℝ) := by
    intro ts h
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := h t (List.mem_cons_self)
      have hs := ih (fun u hu => h u (List.mem_cons_of_mem t hu))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul]
      exact (add_le_add ht hs).trans_eq (add_comm _ _)
  calc
    _ ≤ ((localTerms x r).length : ℝ) * (Nat.factorial 12 : ℝ) :=
      aux _ (all_localTerms_mem_coeff x r)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast localTerms_count x r
end XuGap.ActualLocalGaugeComparison851

#print axioms XuGap.ActualLocalGaugeComparison851.all_localTerms_mem_coeff
#print axioms XuGap.ActualLocalGaugeComparison851.all_localTerms_mem_word
#print axioms XuGap.ActualLocalGaugeComparison851.localTerms_absCoefficientTotal
