import PressureRatio.Tilt

/-! The upper estimate holds simultaneously for every row of every admissible tilt. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem tilt_norm (h : 0 < u i) (N : ℕ) (z : ℂ) :
    ‖(tilt X u).FP i N z‖ = u i * ‖X.FP i N z‖ := by
  simp only [tilt,norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_pos h]

theorem tilt_size (g : Frame X) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ i N,
      DifferentiableOn ℂ ((fixed X t).F i N) (Metric.ball 0 X.R) ∧
      DifferentiableOn ℂ ((fixed X t).FP i N) (Metric.ball 0 X.R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖(fixed X t).F i N z‖ ≤ Real.exp (M * X.V i) ∧
        ‖(fixed X t).FP i N z‖ ≤ Real.exp (M * X.V i) := by
  obtain ⟨M,m⟩ := g.size
  refine ⟨M,fun t h h' i N => ?_⟩
  obtain ⟨a,b,f⟩ := m i N
  refine ⟨a,b.const_mul (t : ℂ),fun z hz => ⟨(f z hz).1,?_⟩⟩
  rw [fixed,tilt_norm h]
  exact (mul_le_of_le_one_left (norm_nonneg _) h').trans (f z hz).2

theorem tilt_real (g : Frame X) (p : 0 < t) (i N : ℕ) (hx : x ∈ Icc X.lo X.hi) :
    ((fixed X t).F i N x).im = 0 ∧ 0 < ((fixed X t).F i N x).re ∧
    ((fixed X t).FP i N x).im = 0 ∧ 0 ≤ ((fixed X t).FP i N x).re ∧
    ((fixed X t).b i N x).im = 0 := by
  obtain ⟨a,b,w,h,y⟩ := g.real i N x hx
  refine ⟨a,b,?_,?_,y⟩
  · simp [fixed,tilt,Complex.mul_im,w]
  · simpa [fixed,tilt,Complex.mul_re] using mul_nonneg p.le h

theorem tilt_ratio (g : Frame X) (i N : ℕ) (hx : x ∈ Icc X.lo X.hi) :
    (fixed X t).rat i N x = ((fixed X t).FP i N x).re / ((fixed X t).F i N x).re := by
  change t * X.rat i N x = _
  simp [fixed,tilt,Complex.mul_re,g.ratio i N x hx,mul_div_assoc]

end PressureRatio

#print axioms PressureRatio.tilt_norm
#print axioms PressureRatio.tilt_size
#print axioms PressureRatio.tilt_real
#print axioms PressureRatio.tilt_ratio
