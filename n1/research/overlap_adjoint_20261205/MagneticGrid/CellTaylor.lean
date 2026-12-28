import SmoothEdge

/-!
# Uniform first-order Taylor remainder on a fixed compact cell

Apply the segment bound first to the time derivative and then to
the difference after the affine term has been removed.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem time_derivative (F : Vec × ℝ → E) (h : ContDiff ℝ 2 F) (x : Vec) (t : ℝ) :
    HasDerivAt (fun s => F (x,s)) (fderiv ℝ F (x,t) (0,1)) t :=
  ((h.differentiable (by norm_num)) (x,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

theorem cell_taylor (F : Vec × ℝ → E) (h : ContDiff ℝ 2 F)
    (s : Set Vec) (compact : IsCompact s) (conv : Convex ℝ s)
    (D : Vec → E) (at_zero : ∀ x, HasDerivAt (fun t => F (x,t)) (D x) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      ‖F (x,t) - F (x,0) - t • D x‖ ≤ C*t^2 := by
  let G : Vec × ℝ → E := fun p => fderiv ℝ F p (0,1)
  have hG : ContDiff ℝ 1 G :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let T := s ×ˢ Icc (0:ℝ) 1
  have ht : IsCompact T := compact.prod isCompact_Icc
  have hc : Convex ℝ T := conv.prod (convex_Icc _ _)
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn (hG.continuous_fderiv le_rfl).continuousOn
  have le : C ≤ |C|+1 := by linarith [le_abs_self C]
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx t ht
  have hz : G (x,0) = D x := (time_derivative F h x 0).unique (at_zero x)
  have b (u : ℝ) (hu : u ∈ Ico (0:ℝ) t) :
      ‖G (x,u) - D x‖ ≤ (|C|+1)*t := by
    rw [← hz]
    have p : (x,(0:ℝ)) ∈ T := ⟨hx,left_mem_Icc.mpr zero_le_one⟩
    have q : (x,u) ∈ T := ⟨hx,hu.1,hu.2.le.trans ht.2⟩
    have r := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hG.differentiable le_rfl) y) (fun y hy => (hC y hy).trans le) p q
    have hn : ‖(x,u) - (x,(0:ℝ))‖ = u := by
      simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hu.1,hu.1]
    rw [hn] at r
    exact r.trans (mul_le_mul_of_nonneg_left hu.2.le (by positivity))
  have d (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :
      HasDerivWithinAt (fun v : ℝ => F (x,v) - v • D x) (G (x,u) - D x) (Icc 0 t) u := by
    have a : HasDerivAt (fun v : ℝ => v • D x) (D x) u := by
      simpa using (hasDerivAt_id u).smul_const (D x)
    exact ((time_derivative F h x u).sub a).hasDerivWithinAt
  have a := norm_image_sub_le_of_norm_deriv_le_segment' d b t (right_mem_Icc.mpr ht.1)
  rw [zero_smul,sub_zero,sub_zero,sub_right_comm, mul_assoc,←pow_two] at a
  exact a

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.time_derivative
#print axioms XuGap.MagneticGrid.cell_taylor
