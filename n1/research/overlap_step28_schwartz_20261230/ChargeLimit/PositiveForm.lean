import ChargeLimit.ReflectionForm

/-! Finite forms with repetitions of the same word. -/
noncomputable section
open Paper
open scoped InnerProductSpace ComplexOrder ComplexConjugate
namespace ChargeLimit.Reflection
open GNS Physical

lemma form_positive {K : MatrixEntry} (hp : Positive K) {ι : Type}
    (s : Finset ι) (u : ι → Word) (a : ι → ℂ) : 0 ≤ form s u a K := by
  obtain ⟨R⟩ := hp.space
  let v := ∑ i ∈ s, a i • R.embed (ket (u i))
  have he : ⟪v,v⟫_ℂ = form s u a K := by
    unfold v
    rw [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,
      R.pairing,gram_ket,form,mul_assoc,mul_left_comm]
  rw [← he,inner_self_eq_norm_sq_to_K]
  change 0 ≤ (‖v‖:ℂ)^2
  rw [← Complex.ofReal_pow]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩

end ChargeLimit.Reflection
