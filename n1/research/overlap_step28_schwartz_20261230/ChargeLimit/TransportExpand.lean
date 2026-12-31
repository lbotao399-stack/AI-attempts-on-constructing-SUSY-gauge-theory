import ChargeLimit.TransportAggregate

/-! The constant, linear and second-order Taylor terms all pay the same power. The three pre-ratio bounds are summed before choosing the ratio. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B X : ℝ}

def Expanded (B L X : ℝ) (u : V) : Prop :=
  ∃ f : Fin 3 → V,
    u = ∑ i, ((L^(-(i.val:ℝ)) : ℝ):ℂ) • f i ∧
    ∀ i, ‖f i‖ ≤ (B/3 * X) * L^((i.val:ℝ)-11/2)

lemma Expanded.term (hl : 0 < L) {i : Fin 3} {v : V}
    (he : ‖v‖ ≤ (B/3 * X) * L^((i.val:ℝ)-11/2)) :
    ‖((L^(-(i.val:ℝ)) : ℝ):ℂ) • v‖ ≤ (B/3 * X) * L^(-(11/2:ℝ)) := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hl _)]
  apply (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hl.le _)).trans
  rw [mul_left_comm,← Real.rpow_add hl,
    show -(i.val:ℝ) + ((i.val:ℝ)-11/2) = -(11/2:ℝ) by ring]

theorem Expanded.cost (hl : 0 < L) {u : V} (hu : Expanded B L X u) :
    Real.sqrt L * ‖u‖ ≤ (B/L * X) / L^4 := by
  obtain ⟨f,rfl,hf⟩ := hu
  have he := (norm_sum_le (Finset.univ : Finset (Fin 3))
    (fun i => ((L^(-(i.val:ℝ)) : ℝ):ℂ) • f i)).trans
    (Finset.sum_le_sum (fun i _ => term hl (hf i)))
  apply (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans
  have hs : Real.sqrt L * L ^ (-(11/2:ℝ)) = (L^5)⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hl,show (1/2:ℝ)+ -(11/2) = -5 by norm_num,
      Real.rpow_neg hl.le]
    norm_cast
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by
    rw [← mul_assoc 3,← mul_assoc,mul_right_comm,hs]
    field_simp)

end ChargeLimit.Transport
