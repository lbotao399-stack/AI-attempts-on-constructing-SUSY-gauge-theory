import ChargeGrid

/-! # Vacuum pairings by spatial averaging, without spectral projectors -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paper
open scoped InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Word" => List (Field × 𝓢(Space,ℂ))

private theorem charge_average_square {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → T.H ≃ₗᵢ[ℂ] T.H) (v q : T.H) {B δ : ℝ}
    (hpack : ‖∑ i, U i v‖^2 ≤ (Fintype.card ι : ℝ)*B)
    (hd : ∀ i, ‖U i q - q‖^2 ≤ δ) :
    ‖⟪v,q⟫_ℂ‖^2 ≤ 2 * (B*‖q‖^2/(Fintype.card ι : ℝ) + ‖v‖^2*δ) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; positivity
  let z (i : ι) : ℂ := ⟪U i v,U i q - q⟫_ℂ
  have he : (n:ℂ) * ⟪v,q⟫_ℂ = ⟪∑ i, U i v,q⟫_ℂ + ∑ i, z i := by
    simp only [z,inner_sub_right,LinearIsometryEquiv.inner_map_map,Finset.sum_sub_distrib,
      sum_inner,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold n
    rw [Complex.ofReal_natCast,add_sub_cancel]
  have h1 : ‖⟪∑ i, U i v,q⟫_ℂ‖^2 ≤ n * B * ‖q‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpack (sq_nonneg _)
  have hi (i : ι) : ‖z i‖^2 ≤ ‖v‖^2 * δ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow,LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)
  have h2 : ‖∑ i, z i‖^2 ≤ n * (n * (‖v‖^2 * δ)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun i => ‖z i‖)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hn.le)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  calc
    _ = ‖(n:ℂ) * ⟪v,q⟫_ℂ‖^2 := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,mul_pow]
    _ ≤ (‖⟪∑ i, U i v,q⟫_ℂ‖ + ‖∑ i, z i‖)^2 := by
      rw [he]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * (n * B * ‖q‖^2 + n * (n * (‖v‖^2*δ))) := by
      nlinarith only [h1,h2,sq_nonneg (‖⟪∑ i, U i v,q⟫_ℂ‖ - ‖∑ i, z i‖)]
    _ = n^2 * (2 * (B*‖q‖^2/n + ‖v‖^2*δ)) := by field_simp

namespace IsWightman

/-- The finite bound separates a volume-averaging term from a
translation error. L bounds the compact support of the probe. -/
theorem charge_average_bound (hw : IsWightman T) (w : Word)
    (ho : chargeWordSign w = -1) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ p ∈ w, ∀ x ∈ tsupport p.2, ‖x‖ ≤ L)
    (q : T.H) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ a : Space, a 3 = 0 → ‖T.poincare a 1 q - q‖^2 ≤ D * ‖a‖^2)
    (m : ℕ) (hm : 0 < m) :
    ‖⟪(T.word w Ω:T.H),q⟫_ℂ‖^2 ≤ 2 *
      ((‖(T.word w Ω:T.H)‖^2 + ‖(T.chargeAdjWord w Ω:T.H)‖^2)*‖q‖^2 / (m:ℝ)^3 +
       ‖(T.word w Ω:T.H)‖^2*(D * (3 * (4*L+1)^2 * (m:ℝ)^2))) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hc : (Fintype.card (Fin 3 → Fin m) : ℝ) = (m:ℝ)^3 := by simp
  have h := hw.charge_grid_packing w ho Ω hΩ hL hb m
  rw [← hc] at h ⊢
  exact charge_average_square (T:=T) (fun i : Fin 3 → Fin m => T.poincare (chargeGrid L i) 1)
    (T.word w Ω) q h (fun i => (hd _ (chargeGrid_time L i)).trans
      (mul_le_mul_of_nonneg_left (chargeGrid_norm L i) hD))

end IsWightman

end
end Paper
