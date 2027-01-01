import PressureRatio.Weights

/-! Uniform analytic upper bounds and a joint lower witness on the diagonal. No matching property is asserted for the diagonal. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem row_sizes (g : Frame X) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ i N,
      DifferentiableOn ℂ ((row X t).F i N) (Metric.ball 0 X.R) ∧
      DifferentiableOn ℂ ((row X t).FP i N) (Metric.ball 0 X.R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖(row X t).F i N z‖ ≤ Real.exp (M * X.V i) ∧
        ‖(row X t).FP i N z‖ ≤ Real.exp (M * X.V i) := by
  obtain ⟨M,k⟩ := tilt_size g
  refine ⟨M+(M+1), fun t ht w i N => ?_⟩
  obtain ⟨a,b,p⟩ := k t ht w i N
  refine ⟨a.mul (a.add b), a.mul b, fun z hz => ?_⟩
  obtain ⟨c,d⟩ := p z hz
  have h : Real.exp (M * X.V i) + Real.exp (M * X.V i) ≤ Real.exp ((M+1)*X.V i) := by
    rw [add_mul,one_mul,Real.exp_add,← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [g.volume_one i,Real.add_one_le_exp (X.V i)])
      (Real.exp_pos _).le
  simp only [row,sharePair,norm_mul]
  rw [add_mul,Real.exp_add]
  exact ⟨mul_le_mul c ((norm_add_le _ _).trans ((add_le_add c d).trans h))
    (norm_nonneg _) (Real.exp_pos _).le, mul_le_mul c
      (d.trans ((le_add_of_nonneg_left (Real.exp_pos _).le).trans h)) (norm_nonneg _) (Real.exp_pos _).le⟩

theorem panel_points (g : Input X u) : JointPoint (panel X u) := by
  obtain ⟨A,h⟩ := paired_high g.raw g.high
  obtain ⟨B,s⟩ := log_bound g
  refine ⟨A+B,fun i N => ?_⟩
  obtain ⟨y,hy,z,_⟩ := h i N
  have hm : Real.exp (-((A+B)*X.V i)) ≤ ‖(panel X u).FP i N y‖ := by
    rw [show (panel X u).FP i N y = (u i : ℂ) * (sharePair X).FP i N y by
      simp only [panel,sharePair,tilt];ring, norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (g.wt.pos i)]
    exact move_lower (g.wt.pos i) (s i) z
  refine ⟨y,hy,hm,hm.trans ?_⟩
  have k := at_row g i
  obtain ⟨a,b,c,d,_⟩ := k.real i N y hy
  change ‖(row X (u i)).FP i N y‖ ≤ ‖(row X (u i)).F i N y‖
  rw [norm_real_pos c d,norm_real_pos a b.le]
  have w := fixed_frame g.raw g.high (g.wt.pos i) (g.wt.small i)
  change ((sharePair (fixed X (u i))).FP i N y).re ≤ ((sharePair (fixed X (u i))).F i N y).re
  rw [(real_sum i N w hy).1,(real_sum i N w hy).2]
  nlinarith [sq_nonneg (((fixed X (u i)).F i N y).re)]

end PressureRatio

#print axioms PressureRatio.row_sizes
#print axioms PressureRatio.panel_points
