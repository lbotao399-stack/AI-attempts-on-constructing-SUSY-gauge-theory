import SignedRows.ClassBoxes

/-! All occurrence classes can be summed independently at one quarter of the charged length. No bound on the number of input paths is used. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
variable {n : ℕ}

def reserve (τ : Fin n → ℕ) := ∏ i, Real.exp ((τ i:ℝ)/4)
def decay (τ : Fin n → ℕ) := ∏ i, Real.exp (-(τ i:ℝ)/4)

theorem reserve_ge (τ : Fin n → ℕ) : 1 ≤ reserve τ :=
  Finset.one_le_prod (fun _ _ => Real.one_le_exp_iff.mpr (by positivity))

theorem decay_pos (τ : Fin n → ℕ) : 0 < decay τ :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem charged (τ : Fin n → ℕ) :
    (∏ i, Real.exp ((τ i:ℝ)/2)) * decay τ = reserve τ := by
  rw [decay,reserve,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← Real.exp_add]; congr 1; ring

theorem finite_decay (t : Finset (Fin n → ℕ)) :
    ∑ τ ∈ t, decay τ ≤ (1-Real.exp (-(1:ℝ)/4))⁻¹ ^ n := by
  let u := t.biUnion fun τ => Finset.univ.image τ
  have hu : t ⊆ box n u := fun τ ht => Fintype.mem_piFinset.mpr (fun i =>
    Finset.mem_biUnion.mpr ⟨τ,ht, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hu (fun τ _ _ => (decay_pos τ).le)).trans ?_
  unfold decay box
  rw [← Finset.prod_univ_sum (fun _ : Fin n => u) (fun _ k => Real.exp (-(k:ℝ)/4)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos (-(1:ℝ)/4)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [← hs.tsum_eq]
  refine le_trans (le_of_eq ?_) (hs.summable.sum_le_tsum u (fun i _ => pow_nonneg (Real.exp_pos _).le i))
  exact Finset.sum_congr rfl fun k _ => by
    rw [← Real.exp_nat_mul]; congr 1; ring

theorem decay_budget (n : ℕ) :
    Summable (decay (n := n)) ∧ (∑' τ : Fin n → ℕ, decay τ) ≤
      (1-Real.exp (-(1:ℝ)/4))⁻¹ ^ n :=
  ⟨summable_of_sum_le (fun τ => (decay_pos τ).le) finite_decay,
    Real.tsum_le_of_sum_le (fun τ => (decay_pos τ).le) finite_decay⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.reserve
#print axioms XuGap.SignedRows.decay
#print axioms XuGap.SignedRows.reserve_ge
#print axioms XuGap.SignedRows.decay_pos
#print axioms XuGap.SignedRows.charged
#print axioms XuGap.SignedRows.finite_decay
#print axioms XuGap.SignedRows.decay_budget
