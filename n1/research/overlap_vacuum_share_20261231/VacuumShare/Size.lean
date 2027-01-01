import VacuumShare.Frame

/-! Both products obey the analytic volume bounds. A joint real witness supplies their lower bounds. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

variable {X : Model}

def JointPoint (X : Model) : Prop :=
  ∃ A : ℝ, ∀ i N, ∃ y ∈ Icc X.lo X.hi,
    Real.exp (-(A*X.V i)) ≤ ‖X.FP i N y‖ ∧ Real.exp (-(A*X.V i)) ≤ ‖X.F i N y‖

theorem paired_size (g : Frame X) :
    ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ ((sharePair X).F i N) (Metric.ball 0 X.R) ∧
     DifferentiableOn ℂ ((sharePair X).FP i N) (Metric.ball 0 X.R) ∧
     ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖(sharePair X).F i N z‖ ≤ Real.exp (M * X.V i) ∧
        ‖(sharePair X).FP i N z‖ ≤ Real.exp (M * X.V i) := by
  obtain ⟨M,k⟩ := g.size
  refine ⟨M+(M+1), fun i N => ?_⟩
  obtain ⟨a,b,p⟩ := k i N
  refine ⟨a.mul (a.add b), a.mul b, fun z hz => ?_⟩
  obtain ⟨c,d⟩ := p z hz
  have h : Real.exp (M * X.V i) + Real.exp (M * X.V i) ≤ Real.exp ((M+1)*X.V i) := by
    rw [add_mul, one_mul, Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [g.volume_one i,Real.add_one_le_exp (X.V i)])
      (Real.exp_pos _).le
  simp only [sharePair, norm_mul]
  rw [add_mul,Real.exp_add]
  exact ⟨mul_le_mul c ((norm_add_le _ _).trans ((add_le_add c d).trans h))
    (norm_nonneg _) (Real.exp_pos _).le, mul_le_mul c
      (d.trans ((le_add_of_nonneg_left (Real.exp_pos _).le).trans h)) (norm_nonneg _) (Real.exp_pos _).le⟩

theorem paired_high (g : Frame X) (p : JointPoint X) :
    JointPoint (sharePair X) := by
  obtain ⟨A,h⟩ := p
  refine ⟨2*A,fun i N => ?_⟩
  obtain ⟨y,hy,k,t⟩ := h i N
  obtain ⟨a,f,b,w,_⟩ := g.real i N y hy
  have ord : ‖X.FP i N y‖ ≤ ‖X.F i N y + X.FP i N y‖ := by
    rw [norm_real_pos b w]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re]
    exact le_add_of_nonneg_left f.le
  refine ⟨y,hy,?_⟩
  simp only [sharePair, norm_mul]
  rw [show -(2*A * X.V i) = -(A*X.V i) + -(A*X.V i) by ring,Real.exp_add]
  exact ⟨mul_le_mul t k (Real.exp_pos _).le (norm_nonneg _),
    mul_le_mul t (k.trans ord) (Real.exp_pos _).le (norm_nonneg _)⟩

end VacuumShare

#print axioms VacuumShare.paired_size
#print axioms VacuumShare.paired_high
