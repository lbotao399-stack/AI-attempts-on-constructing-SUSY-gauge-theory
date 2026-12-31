import PressureRatio.Cap

/-! The magnetic point survives with its log price increased by at most the tilt per unit volume. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem move_lower {V A B f : ℝ} (h : 0 < t) (b : -Real.log t ≤ B * V)
    (p : Real.exp (-(A*V)) ≤ f) : Real.exp (-((A+B)*V)) ≤ t*f := by
  have m : -((A+B)*V) ≤ Real.log t + -(A*V) := by linarith
  apply (Real.exp_le_exp.mpr m).trans
  rw [Real.exp_add, Real.exp_log h]
  exact mul_le_mul_of_nonneg_left p h.le

theorem fixed_high (g : Frame X) (w : JointPoint X) (p : 0 < t) :
    JointPoint (fixed X t) := by
  obtain ⟨A,hA⟩ := w
  refine ⟨A+|Real.log t|,fun i N => ?_⟩
  obtain ⟨y,hy,k,a⟩ := hA i N
  refine ⟨y,hy,?_,?_⟩
  · rw [fixed,tilt_norm p]
    exact move_lower p ((neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) (g.volume_one i))) k
  · refine le_trans ?_ a
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (zero_le_one.trans (g.volume_one i)))

theorem fixed_frame (g : Frame X) (w : JointPoint X) (p : 0 < t) (b : t ≤ 1) :
    Frame (fixed X t) := by
  obtain ⟨M,hM⟩ := tilt_size g
  obtain ⟨A,hA⟩ := fixed_high g w p
  refine ⟨g.R,g.lo,g.hi,g.C₁,g.space,g.kpos,g.volume_one,g.volume_step,⟨M,hM t p b⟩,g.point,
    fun i N _ hx => tilt_real g p i N hx,fun i N _ hx => tilt_ratio g i N hx,⟨A,?_⟩,
    fun i N _ hx => (g.smooth i N _ hx).const_mul t,g.rate,?_,g.shift⟩
  · intro i N
    obtain ⟨x,hx,q,_⟩ := hA i N
    exact ⟨x,hx,q⟩
  · intro i N
    exact congrArg (fun f : ℝ → ℝ => fun y => t * f y) (g.same i N)

end PressureRatio

#print axioms PressureRatio.move_lower
#print axioms PressureRatio.fixed_high
#print axioms PressureRatio.fixed_frame
