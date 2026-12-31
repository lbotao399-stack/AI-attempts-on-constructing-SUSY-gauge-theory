import ChargeLimit.MajoranaMotion
import ChargeLimit.Motion

/-! Intertwining the antilinear operation in the word pairing. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames

lemma conjugation_left (r s α : Fin 4) (F : Paper.Field → ℂ) :
    ∑ l, conjugation (.strength r s α) l * F l =
      ∑ β, (-(chargeConj * gamma 3) β α) * F (.strength r s β) := by
  rw [sum_fields]
  simp only [conjugation,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

lemma conjugation_right (r s α : Fin 4) (F : Paper.Field → ℂ) :
    ∑ l, F l * conjugation l (.strength r s α) =
      ∑ β, F (.strength r s β) * (-(chargeConj * gamma 3) α β) := by
  rw [sum_fields]
  simp only [conjugation,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj
      simp [hj]
    simp
  · intro i _ hi
    simp [hi]
  simp

theorem conjugation_covariance (A : Spin) (l j : Paper.Field) :
    ∑ i, star (covariance A l i) * conjugation i j =
    ∑ i, conjugation l i * covariance A i j := by
  cases l <;> cases j
  · rename_i u v
    cases u <;> cases v <;> simp [sum_fields,covariance,conjugation]
  · simp [sum_fields,covariance,conjugation]
  · simp [sum_fields,covariance,conjugation]
  rename_i r s α i j δ
  rw [conjugation_right,conjugation_left]
  have he := congrArg (fun z => (lorentz A i r:ℂ) * lorentz A j s * z)
    (spinor_bar A⁻¹ α δ)
  simp only [Finset.mul_sum] at he
  simpa only [covariance,star_mul',Complex.star_def,Complex.conj_ofReal,
    map_mul,mul_comm,mul_assoc,mul_left_comm] using he

lemma mirror_push (a : X) (A : Spin) (f : Test) :
    mirror (CoreDomain.push a A f) = CoreDomain.push a A (mirror f) := by
  apply push_unique
  intro x
  rw [mirror_apply,mirror_apply]
  exact congrArg star (CoreDomain.push_eval a A f x)

end ChargeLimit.Physical.Frames
