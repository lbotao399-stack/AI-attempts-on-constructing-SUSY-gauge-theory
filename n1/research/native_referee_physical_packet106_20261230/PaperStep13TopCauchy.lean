import PaperStep13TopInverse
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Metric
namespace Paper.Step13TopInverse

/-- Same actual Cauchy line as original Trajectory, applied to the
altered physical startup shift on its genuine enlarged complex band. -/
theorem line_deriv_bound (f:ℂ→ℂ) (R C:ℝ) (hR:0<R)
    (hd:∀ t:ℝ,t∈Icc (0:ℝ) 1→DiffContOnCl ℂ f (ball (t:ℂ) R))
    (hv:∀ t:ℝ,t∈Icc (0:ℝ) 1→∀ z∈sphere (t:ℂ) R,‖f z‖≤C) :
    ‖f 1-f 0‖≤C/R := by
  let g:ℝ→ℂ:=fun t=>f (t:ℂ)
  have hder (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt g (deriv f (t:ℂ)) (Icc (0:ℝ) 1) t :=
    ((hd t ht).differentiableAt isOpen_ball (mem_ball_self hR)).hasDerivAt.comp_ofReal.hasDerivWithinAt
  have hbound (t:ℝ) (ht:t∈Ico (0:ℝ) 1) :
      ‖deriv f (t:ℂ)‖≤C/R :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hd t ⟨ht.1,ht.2.le⟩) (hv t ⟨ht.1,ht.2.le⟩)
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound

/-- On the physical 2A disk, use actual Cauchy spare R. No Lipschitz
constant for the top shift is assumed beyond its holomorphic bounded
extension on the actual broader startup complex band. -/
theorem actual_top_cauchy (target : ℂ) (C : ℂ→ℂ) (A R : ℝ)
    (_hA : 0<A) (hR : 0<R)
    (hbound : ∀ z∈closedBall target (2*A+R), ‖C z‖≤A)
    (hhol : DifferentiableOn ℂ C (ball target (2*A+2*R)))
    (z w : ℂ) (hz:z∈closedBall target (2*A)) (hw:w∈closedBall target (2*A)) :
    ‖C z-C w‖≤A/R*‖z-w‖ := by
  by_cases he:z=w
  · simp [he]
  let d:=z-w
  have hd:0<‖d‖:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let ρ:=R/‖d‖
  have hρ:0<ρ:=div_pos hR hd
  let f:ℂ→ℂ := fun u=>C (w+u*d)
  have hseg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      ‖w+(t:ℂ)*d-target‖≤2*A := by
    have h1:‖w-target‖≤2*A:=by simpa [mem_closedBall,dist_eq_norm] using hw
    have h2:‖z-target‖≤2*A:=by simpa [mem_closedBall,dist_eq_norm] using hz
    have hdecomp : w+(t:ℂ)*d-target = (1-(t:ℂ))*(w-target)+(t:ℂ)*(z-target) := by
      dsimp [d]; ring
    rw [hdecomp]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,show (1-(t:ℂ))=((1-t:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht.2]),abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h2 ht.1]
  have harg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (u:ℂ)
      (hu:‖u-(t:ℂ)‖≤ρ) :
      ‖w+u*d-target‖≤2*A+R := by
    have e : w+u*d-target=(w+(t:ℂ)*d-target)+(u-(t:ℂ))*d := by ring
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hm:=mul_le_mul_of_nonneg_right hu hd.le
    have hr : ρ*‖d‖=R:=by dsimp [ρ]; field_simp
    rw [hr] at hm
    linarith [hseg t ht]
  have hD (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      DiffContOnCl ℂ f (ball (t:ℂ) ρ) := by
    have hdiff : DifferentiableOn ℂ f (closedBall (t:ℂ) ρ) := by
      intro u hu
      have hu' : ‖u-(t:ℂ)‖≤ρ:=by simpa [mem_closedBall,dist_eq_norm] using hu
      have hmem : w+u*d∈ball target (2*A+2*R) := by
        rw [mem_ball,dist_eq_norm]
        linarith [harg t ht u hu']
      exact ((hhol.differentiableAt (isOpen_ball.mem_nhds hmem)).comp u
        ((differentiableAt_const (𝕜 := ℂ) w).add (differentiableAt_id.mul (differentiableAt_const d)))).differentiableWithinAt
    exact ⟨hdiff.mono (by intro u hu; exact mem_closedBall.mpr (mem_ball.mp hu).le),
      hdiff.continuousOn.mono (closure_ball_subset_closedBall)⟩
  have hv (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (u:ℂ) (hu:u∈sphere (t:ℂ) ρ) : ‖f u‖≤A := by
    apply hbound
    rw [mem_closedBall,dist_eq_norm]
    exact harg t ht u (by simpa [mem_sphere,dist_eq_norm] using (mem_sphere.mp hu).le)
  have hh:=line_deriv_bound f ρ A hρ hD hv
  have h1 : f 1=C z:=by dsimp [f,d]; simp
  have h0 : f 0=C w:=by dsimp [f]; simp
  rw [h1,h0] at hh
  exact hh.trans_eq (by dsimp [ρ,d]; rw [div_div_eq_mul_div,mul_div_right_comm])

#print axioms Paper.Step13TopInverse.line_deriv_bound
#print axioms Paper.Step13TopInverse.actual_top_cauchy
end Paper.Step13TopInverse
