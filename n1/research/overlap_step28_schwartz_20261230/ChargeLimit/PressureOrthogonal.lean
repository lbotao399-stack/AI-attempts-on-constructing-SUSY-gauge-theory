import ChargeLimit.PressureFrob

/-! Pythagoras for a finite sum of matrices on disjoint entries. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
variable {ι : Type} [Fintype ι]

lemma square_disjoint (v : ι → ℂ) (h : ∀ ⦃i j⦄, v i ≠ 0 → v j ≠ 0 → i = j) :
    ‖∑ i, v i‖^2 = ∑ i, ‖v i‖^2 := by
  classical
  by_cases hz : ∀ i, v i = 0
  · simp [hz]
  obtain ⟨t,ht⟩ := not_forall.mp hz
  have he (i : ι) (_ : i ∈ Finset.univ) (hi : i ≠ t) : v i = 0 :=
    by_contra fun hv => hi (h hv ht)
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) he,
    Finset.sum_eq_single_of_mem t (Finset.mem_univ _)
      (fun i hi hn => by rw [he i hi hn,norm_zero,zero_pow (by decide : 2 ≠ 0)])]

omit [DecidableEq n] in
theorem size_sum (M : ι → Matrix n n ℂ)
    (h : ∀ p q, ∀ ⦃i j⦄, M i p q ≠ 0 → M j p q ≠ 0 → i = j) :
    size (∑ i, M i) = ∑ i, size (M i) := by
  simp only [expand,Matrix.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => square_disjoint (fun i => M i p q) (h p q)

end ChargeLimit.Pressure
