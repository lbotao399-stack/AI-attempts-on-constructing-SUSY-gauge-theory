import SampledWord

/-!
# Uniform Lipschitz constants for the physical action and the reference links
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

variable {n : ℕ} [NeZero n]

theorem smooth_rotate : ContDiff ℝ 1 (fun p : Mat × Fiber => rotate p.1 p.2) := by
  have st : ContDiff ℝ 1 (fun p : Mat × Fiber => star p.1) :=
    (starL' ℝ : Mat ≃L[ℝ] Mat).contDiff.comp contDiff_fst
  let k (p : Mat × Fiber) (j : Fin 3) :=
    ∑ l, (realCoeff j (p.1 * colorBasis l * star p.1):ℂ) • p.2 l
  have a : ContDiff ℝ 1 k := by
    apply contDiff_pi.mpr
    intro j
    apply ContDiff.sum
    intro l _
    have c : ContDiff ℝ 1 (fun p : Mat × Fiber => realCoeff j (p.1 * colorBasis l * star p.1)) :=
      (realCoeff j).contDiff.comp ((contDiff_fst.mul contDiff_const).mul st)
    have b : ContDiff ℝ 1 (fun p : Mat × Fiber => p.2 l) :=
      ((PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) l).restrictScalars ℝ).contDiff.comp contDiff_snd
    simp only [Complex.coe_smul]
    exact c.smul b
  exact insertSpins.contDiff.comp a

theorem physical_rotation (g : SU2) (v : Fiber) : rotate (fundamental g) v = fiberAct g v := by
  have h : special (unitaryLink g) (special_link g) = g := rfl
  exact (rotate_actual _ (special_link g) v).trans (congrArg (fun k => fiberAct k v) h)

theorem link_norm (g : SU2) : ‖fundamental g‖ = 1 := ActualU1GaugeAdmissionU01.fund_norm_one g

theorem uniform_color :
    ∃ C : ℝ, 0 < C ∧ ∀ (g h : SU2) (v : Fiber),
      ‖fiberAct g v - fiberAct h v‖ ≤ C*‖fundamental g - fundamental h‖*‖v‖ := by
  let s := Metric.closedBall (0:Mat) 1 ×ˢ Metric.closedBall (0:Fiber) 1
  have c : Convex ℝ s := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have k : IsCompact s := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have a := smooth_rotate
  obtain ⟨C,e⟩ := k.exists_bound_of_continuousOn (a.continuous_fderiv le_rfl).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro g h v
  by_cases hv : v=0
  · simp [hv]
  have p := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ p.ne']
  have inside (z : SU2) : (fundamental z,u) ∈ s :=
    ⟨by simp [Metric.mem_closedBall,link_norm],by simp [Metric.mem_closedBall,hu]⟩
  have b := c.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (a.differentiable le_rfl) y)
    (fun y hy => (e y hy).trans (by linarith [le_abs_self C] : C ≤ |C|+1)) (inside h) (inside g)
  simp only [physical_rotation,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (norm_nonneg _)] at b
  have eq : ‖v‖ • u = v := smul_inv_smul₀ p.ne' v
  calc
    _ = ‖‖v‖ • (fiberAct g u - fiberAct h u)‖ := by rw [smul_sub,←act_real,←act_real,eq]
    _ ≤ _ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.smooth_rotate
#print axioms XuGap.MagneticGrid.physical_rotation
#print axioms XuGap.MagneticGrid.link_norm
#print axioms XuGap.MagneticGrid.uniform_color
