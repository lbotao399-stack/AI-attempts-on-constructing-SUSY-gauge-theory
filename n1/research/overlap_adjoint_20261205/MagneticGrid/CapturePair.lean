import MotionPrice

/-!
# The physical four-slot coefficient from the two fixed readings
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config Site)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n K : ℕ} [NeZero n] {U : Config n} {ε δ B C D t : ℝ}

omit [NeZero n] in
theorem capture_pair (F : Op n) (four : finrank ℂ (missing F) = 4)
    (cap : captures F K)
    (stable : ∀ u ∈ missing F, gridJ physicalJ u ∈ missing F) :
    measuredPair (missing F) physicalJ K := by
  obtain ⟨u,hu,v,hv,eu,ev,pu,pu'⟩ := two_lines _ four (gridJ physicalJ) stable
  refine ⟨u,hu,v,hv,eu,ev,pu,pu',?_⟩
  let R := (missing F).map asSite.toLinearMap
  have inc : ∀ a ∈ missing F, asSite a ∈ R := fun a ha => ⟨a,ha,rfl⟩
  have low (r : ℝ) : ∀ a ∈ R, weight 1 a / 8 ≤ weight (gridProbe n r K) a := by
    rintro _ ⟨a,ha,rfl⟩
    simpa only [LinearEquiv.coe_coe,grid_norm] using cap a ha r
  have hcross : coeff 1 (partner physicalJ (asSite v)) (asSite u) = 0 := by
    have a := (partner_cross physicalJ physicalJ_anti physicalJ_square 1 (asSite v) (asSite u)).2
    have b : coeff 1 (partner physicalJ (asSite u)) (asSite v) = 0 := by
      change coeff 1 (asSite (gridJ physicalJ u)) (asSite v) = 0
      rw [grid_inner]
      exact inner_eq_zero_symm.mp pu'
    rw [a,b,neg_zero]
  have bound := pair_bound R _ _ (low 0) (low Real.pi) (asSite u) (asSite v)
    (partner physicalJ (asSite v)) (inc _ hu) (inc _ hv) (inc _ (stable _ hv))
    (by rw [grid_norm,eu,one_pow]) (by rw [grid_norm,ev,one_pow])
    (by rw [grid_inner,pu]) hcross
    (fun i => (partner_properties _ physicalJ_anti physicalJ_square (asSite v) i).1)
    (fun i => (partner_properties _ physicalJ_anti physicalJ_square (asSite v) i).2)
  refine ⟨_,slotPair_eq _ physicalJ_anti physicalJ_square _ _ (asSite u) (asSite v),bound,?_⟩
  intro err he
  rw [Complex.add_re,Complex.ofReal_re]
  linarith [neg_le_abs err.re,Complex.abs_re_le_norm err]

omit [NeZero n] in
theorem residual_test {r s : ℝ} (hd : r ≤ 1) (hs : r+s ≤ 1/2) (u v : Fields n)
    (h : smoothTest n r s ‖u‖ ‖v‖) :
    ‖u‖ ≤ 6*(n:ℝ)*‖v‖ := by
  obtain ⟨z,a,b⟩ := h
  have d : 1 ≤ Real.sqrt (4*Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have q := (mul_le_mul_of_nonneg_right d (Real.sqrt_nonneg (residualSq z))).trans (smooth_floor z)
  linarith only [a,q,b,mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (n:ℝ)*‖v‖ by positivity),mul_le_mul_of_nonneg_right hs (norm_nonneg u)]

theorem lower_rescale {u v : Fields n} (h : ‖u‖ ≤ 6*(n:ℝ)*‖v‖) :
    1/(6*(n:ℝ))*‖u‖ ≤ ‖v‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 6*(n:ℝ) by positivity)]
  linarith only [h]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.capture_pair
#print axioms XuGap.MagneticGrid.residual_test
#print axioms XuGap.MagneticGrid.lower_rescale
