import TargetGenerationPolynomials.OrderedSum

/-! Comparison with one unweighted reading. Nonnegativity is only imposed on the limit values. -/

namespace TargetGenerationPolynomials
noncomputable section
open Filter Topology TargetGenerationWords
variable {I : Type} {a : I → ℕ → ℕ → ℝ} {v : I → ℝ} {L : List I} {B : ℝ}
theorem observed_iff (h : ∀ i ∈ L, converges (a i) (v i)) :
    observed L a B ↔ ∀ i ∈ L, v i ≤ B := by
  unfold converges at h
  choose! t outer inner using h
  exact nested outer inner

theorem sum_upper (h : ∀ i ∈ L, v i ≤ B) :
    (L.map v).sum ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons i R ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((R.length : ℝ) * B)]
    exact add_le_add (h i (List.mem_cons_self ..))
      (ih fun _ u => h _ (List.mem_cons_of_mem _ u))

theorem sum_lower (h : ∀ i ∈ L, 0 ≤ v i) (i : I) (hi : i ∈ L) :
    v i ≤ (L.map v).sum := by
  induction L with
  | nil => contradiction
  | cons j R ih =>
    rw [List.map_cons,List.sum_cons]
    have b : ∀ q ∈ R, 0 ≤ v q := fun q hq => h _ (List.mem_cons_of_mem _ hq)
    rcases List.mem_cons.mp hi with rfl|r
    · exact le_add_of_nonneg_right (List.sum_nonneg (by simpa only [List.forall_mem_map] using b))
    · exact (ih b r).trans (le_add_of_nonneg_left (h j (List.mem_cons_self ..)))

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.observed_iff
#print axioms TargetGenerationPolynomials.sum_upper
#print axioms TargetGenerationPolynomials.sum_lower
