import GroundGram

/-!
# A uniform bound on trial coordinates and the exact dimension
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} {r : ℝ}

def closeGram (v : ι → E) (r : ℝ) : Prop :=
  ∀ i j, ‖(if i=j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r

theorem split_norm (x y : ℂ) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa only [sub_add_cancel] using norm_add_le (x-y) y

omit [Fintype ι] in
theorem one_column (a : closeGram v r) (hr : r ≤ 1) (i : ι) : ‖v i‖ ≤ 2 := by
  have h := (a i i).trans hr
  rw [if_pos rfl,norm_sub_rev] at h
  have t := (split_norm ⟪v i,v i⟫_ℂ 1).trans
    (add_le_add h le_rfl)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,norm_one] at t
  change ‖(‖v i‖ : ℂ)‖^2 ≤ (1:ℝ)+1 at t
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at t
  nlinarith

theorem trial_weight (a : closeGram v r) (hr : r ≤ 1)
    (small : (Fintype.card ι:ℝ)*r ≤ 1/2) (c : ι → ℂ) :
    (∑ i, ‖c i‖) ≤ 4*(Fintype.card ι:ℝ)*‖∑ i, c i • v i‖ := by
  let w := ∑ i, c i • v i
  let p := ∑ i, ‖c i‖
  have step (i : ι) : ‖c i‖ ≤ r*p + 2*‖w‖ := by
    have eq : c i - ⟪v i,w⟫_ℂ =
        ∑ j, c j * ((if i=j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ) := by
      simp [w,inner_sum,inner_smul_right,mul_sub,Finset.sum_sub_distrib]
    refine (split_norm _ ⟪v i,w⟫_ℂ).trans ?_
    apply add_le_add
    · rw [eq]
      refine (norm_sum_le _ _).trans ?_
      rw [mul_comm,show p = ∑ i, ‖c i‖ from rfl,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (a i j) (norm_nonneg _)
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (one_column a hr i) (norm_nonneg _))
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  have p0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  change p ≤ (Fintype.card ι:ℝ) * (r*p + 2*‖w‖) at t
  change p ≤ 4*(Fintype.card ι:ℝ)*‖w‖
  linarith only [t,mul_le_mul_of_nonneg_right small p0]

theorem trial_rank (a : closeGram v r) (hr : r ≤ 1)
    (small : (Fintype.card ι:ℝ)*r ≤ 1/2) :
    finrank ℂ (span ℂ (Set.range v)) = Fintype.card ι := by
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have p := trial_weight a hr small c
  rw [h,norm_zero,mul_zero] at p
  exact norm_le_zero_iff.mp ((Finset.single_le_sum (f:=fun j => ‖c j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans p)

theorem trial_operator (a : closeGram v r) (hr : r ≤ 1)
    (small : (Fintype.card ι:ℝ)*r ≤ 1/2) (T : E →ₗ[ℂ] E) {b : ℝ} (hb : 0 ≤ b)
    (err : ∀ i, ‖T (v i)‖ ≤ b) (x : E) (hx : x ∈ span ℂ (Set.range v)) :
    ‖T x‖ ≤ (4*Fintype.card ι*b)*‖x‖ := by
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hx
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖c i‖*b := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (err i) (norm_nonneg _)
    _ = (∑ i, ‖c i‖)*b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right (trial_weight a hr small c) hb).trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.split_norm
#print axioms XuGap.MagneticGrid.one_column
#print axioms XuGap.MagneticGrid.trial_weight
#print axioms XuGap.MagneticGrid.trial_rank
#print axioms XuGap.MagneticGrid.trial_operator
