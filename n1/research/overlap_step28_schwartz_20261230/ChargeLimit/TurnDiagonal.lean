import ChargeLimit.TurnOrthogonal

/-! Quadratic control of each same-color entry on the complex ray. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

lemma column_identity (M : Color) (a : Fin 3) (hm : ∑ b, M b a ^ 2 = 1) :
    -(2:ℂ) * (M-1) a a = ∑ b, (M-1) b a ^ 2 := by
  simp only [Matrix.sub_apply,Matrix.one_apply,sub_sq,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,hm,mul_ite,mul_one,mul_zero,ite_pow,one_pow,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp
  ring

lemma color_quadratic (v : Vec) (z : ℂ) (a : Fin 3) {u : ℝ}
    (hu : ∀ b, ‖(color (ray v z) - 1) b a‖ ≤ u) :
    ‖(color (ray v z) - 1) a a‖ ≤ 2 * u^2 := by
  have h := norm_sum_le Finset.univ (fun b => (color (ray v z) - 1) b a ^ 2)
  rw [← column_identity _ _ (orthogonal v z a),norm_mul,norm_neg,Complex.norm_two] at h
  have ht : (∑ b, ‖(color (ray v z) - 1) b a ^ 2‖) ≤ ∑ _b : Fin 3, u^2 :=
    Finset.sum_le_sum fun b _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu b) _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  linarith only [h,ht,sq_nonneg u]

structure Patch where
  radius : ℝ
  positive : 0 < radius
  K : ℝ
  pos : 0 < K
  bound : ∀ u : Triple, ‖u‖ < radius → ∀ a b, ‖(color u - 1) a b‖ ≤ K * ‖u‖

lemma exists_patch : Nonempty Patch := by
  obtain ⟨d,K,hd,hK,h⟩ := local_bound
  exact ⟨⟨d,hd,K,hK,h⟩⟩

lemma Patch.scale (P : Patch) (h : ‖v‖ * ‖z‖ < P.radius) (i j : Fin 3) :
    ‖(color (ray v z) - 1) i j‖ ≤ P.K * (‖v‖ * ‖z‖) :=
  (P.bound _ ((ray_norm _ _).trans_lt h) _ _).trans
    (mul_le_mul_of_nonneg_left (ray_norm _ _) P.pos.le)

lemma Patch.diagonal (P : Patch) (h : ‖v‖ * ‖z‖ < P.radius) (i : Fin 3) :
    ‖(color (ray v z) - 1) i i‖ ≤ 2 * (P.K * (‖v‖ * ‖z‖))^2 :=
  color_quadratic _ _ i fun b => P.scale h b i

end ChargeLimit.ComplexLink
