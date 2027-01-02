import SeedAffected.Direct

/-! Truncate a comparison matrix only to the declared physical comparison region. Its column sum uses the actual number of nonzero comparisons, with multiplicities still in each coefficient. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open SeedReserves
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : I → J → ℝ} {B : J → K → ℝ} {x : J → ℝ} {y : K → ℝ}
    {s t u v z : ℝ}

def restrict [DecidableEq I] (G : Finset I) (A : I → J → ℝ) (i : I) (j : J) :=
  if i ∈ G then A i j else 0

theorem restricted [DecidableEq I] {G : Finset I} {k : ℕ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i ∈ G, ∑ j, A i j ≤ s) (hc : ∀ i ∈ G, ∀ j, A i j ≤ t)
    (hn : ∀ j, (G.filter (fun i => A i j ≠ 0)).card ≤ k) :
    Bounds (restrict G A) s (k*t) := by
  refine ⟨hs,by positivity,?_,?_,?_⟩
  · intro i j
    unfold restrict
    split
    · exact ha i j
    exact le_rfl
  · intro i
    by_cases h : i ∈ G
    · simpa only [restrict,h,if_true] using hr i h
    simp [restrict,h,hs]
  intro j
  have e : ∑ i, restrict G A i j = ∑ i ∈ G.filter (fun i => A i j ≠ 0), A i j := by
    unfold restrict
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : A i j = 0 <;> simp [h]
  rw [e]
  refine (Finset.sum_le_sum (fun i hi => hc i (Finset.mem_filter.mp hi).1 j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn j)) ht

omit [Fintype I] in
theorem read_add {D : I → J → ℝ} (i : I) :
    read (fun p q => A p q + D p q) x i = read A x i + read D x i := by
  simp only [read,add_mul,Finset.sum_add_distrib]

omit [Fintype I] in
theorem read_scale (i : I) : read (fun p q => z*A p q) x i = z*read A x i := by
  simp only [read,mul_assoc,Finset.mul_sum]

omit [Fintype I] in
theorem read_restricted [DecidableEq I] {G : Finset I} {i : I} (h : i ∈ G) :
    read (restrict G A) x i = read A x i := by
  simp [read,restrict,h]

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.restrict
#print axioms XuGap.SeedAffected.restricted
#print axioms XuGap.SeedAffected.read_add
#print axioms XuGap.SeedAffected.read_scale
#print axioms XuGap.SeedAffected.read_restricted
