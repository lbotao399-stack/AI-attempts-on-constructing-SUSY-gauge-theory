import MarkedProduct.Spin

/-! The half-size bound for terms meeting the cover cut is uniform in the number of layers. It may be used at each of the two placements separately. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

theorem half_iteration {q e : ℕ → ℝ} {s N : ℕ} {b : ℝ} (r : s ≤ N)
    (c : 0 ≤ b) (endpt : q N ≤ 0)
    (h : ∀ i, s ≤ i → i < N → q i ≤ q (i+1)/2 + e i)
    (bound : ∀ i, s ≤ i → i < N → e i ≤ b) :
    q s ≤ 2*b := by
  induction r using Nat.decreasingInduction with
  | self => linarith
  | of_succ j t ih =>
    have a := ih (fun i k => h i (Nat.le_of_succ_le k)) (fun i k => bound i (Nat.le_of_succ_le k))
    linarith only [a,h j le_rfl t,bound j le_rfl t]

def shortValue (n : ℕ) (t : Fin n → ℝ) (u v : Fin n → ℂ) : ℂ :=
  ∑ j, wave (t j) (u j) (v j)

def moment (n : ℕ) (t : Fin n → ℝ) (u v z : Fin n → ℂ) : ℝ :=
  ∑ j, spinCost (t j) (u j) (v j) (z j)

theorem short_error {n : ℕ} {t : Fin n → ℝ} {u v z : Fin n → ℂ}
    (p : ∑ j, z j = 1) : ‖shortValue n t u v - 1‖ ≤ moment n t u v z := by
  rw [shortValue,← p,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => wave_bound _ _ _ _)

structure Column (U : ℂ) (s N : ℕ) : Prop where
  readings : ∃ (n : ℕ) (t : Fin n → ℝ) (u v z : Fin n → ℂ)
    (q e : ℕ → ℝ) (b : ℝ), (∑ j, z j) = 1 ∧
    ‖U - shortValue n t u v‖ ≤ q s ∧
    q N ≤ 0 ∧ (∀ i, s ≤ i → i < N → q i ≤ q (i+1)/2 + e i) ∧
    0 ≤ b ∧ (∀ i, s ≤ i → i < N → e i ≤ b) ∧ moment n t u v z + 2*b ≤ 1/4

theorem column_cap {U : ℂ} {s N : ℕ} (p : s ≤ N) (u : Column U s N) :
    ‖U-1‖ ≤ 1/4 := by
  obtain ⟨n,t,x,y,z,q,e,b,h,g,j,k,c,f,v⟩ := u.readings
  rw [← sub_add_sub_cancel U (shortValue n t x y) 1]
  apply (norm_add_le _ _).trans
  rw [add_comm]
  exact (add_le_add (short_error h) (g.trans (half_iteration p c j k f))).trans v

end MarkedProduct

#print axioms MarkedProduct.half_iteration
#print axioms MarkedProduct.short_error
#print axioms MarkedProduct.column_cap
