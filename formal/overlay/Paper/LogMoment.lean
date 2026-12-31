import Paper.DiskDivision

/-! # Exponential moments of the normalized logarithmic loss

An upper bound on a disk and a lower bound at one point give the
moment needed for the passage from Step 15 to the vacuum argument.
The proof separates the analytic estimate from the physical bound on
the growth of the energy. No reality assumption on the scalar is used. -/

noncomputable section
namespace Paper.Vacuum
open Complex ComplexConjugate Filter Function Metric Set Topology MeasureTheory InnerProductSpace
open YM.CF.VolumeRate
open scoped ENNReal
set_option maxHeartbeats 650000

/-- One zero spends log(3/2) of the available logarithmic deficit.
Convexity splits the exponential into two terms with total weight one. -/
theorem split_exponential {A s u v y : ℝ}
    (sp : 0 < s) (lt : s < A) (yp : 0 < y)
    (loss_le : u ≤ v - Real.log y) :
    Real.exp (s*u/(2*A)) ≤
      ((A-s)/A) * Real.exp (s*v/(2*(A-s))) + (s/A) * y^(-(1/2):ℝ) := by
  have ap := sp.trans lt
  have q := sub_pos.mpr lt
  rw [Real.rpow_def_of_pos yp]
  have e : (A-s)/A + s/A = 1 := by field_simp; ring
  have t := convexOn_exp.2 (mem_univ (s*v/(2*(A-s))))
    (mem_univ (Real.log y * -(1/2))) (div_nonneg q.le ap.le) (div_nonneg sp.le ap.le) e
  simp only [smul_eq_mul] at t
  refine (Real.exp_monotone ?_).trans t
  calc
    _ ≤ s*(v - Real.log y)/(2*A) := by gcongr
    _ = _ := by field_simp; ring

/-- A convex combination of majorants with the same integral bound. -/
theorem combine_integrals {μ : Measure ℝ} {f g u : ℝ → ℝ} {a b C : ℝ}
    (ia : Integrable f μ) (ib : Integrable g μ)
    (fa : (∫ x, f x ∂μ) ≤ C) (gb : (∫ x, g x ∂μ) ≤ C)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (total : a+b = 1)
    (meas : AEStronglyMeasurable u μ)
    (bound : ∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ a*f x+b*g x) :
    Integrable u μ ∧ (∫ x, u x ∂μ) ≤ C := by
  have i : Integrable (fun x => a*f x+b*g x) μ := (ia.const_mul a).add (ib.const_mul b)
  have j := i.mono' meas (bound.mono fun x h => by
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)
  refine ⟨j, (integral_mono_ae j i (bound.mono fun _ h => h.2)).trans ?_⟩
  rw [integral_add (ia.const_mul a) (ib.const_mul b),integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left fa pa) (mul_le_mul_of_nonneg_left gb pb)).trans_eq
    (by rw [← add_mul,total,one_mul])

theorem real_interval_radius {c x : ℝ} (hc : |c| ≤ 1/8)
    (hx : x ∈ Ioc (0:ℝ) (1/8)) : ‖(x:ℂ)-c‖ ≤ 1/4 := by
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs]
  obtain ⟨v,w⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- A nonvanishing function on the inner disk costs a single
Harnack estimate, however many zeros lie outside that disk. -/
theorem no_zero_bound {c M A : ℝ} {f : ℂ → ℂ} (hc : |c| ≤ 1/8)
    (hd : DifferentiableOn ℂ f (closedBall (c:ℂ) (3/4)))
    (hu : ∀ z ∈ closedBall (c:ℂ) (3/4), ‖f z‖ ≤ Real.exp M)
    (hl : Real.exp (M-A) < ‖f c‖)
    (nz : ∀ z ∈ closedBall (c:ℂ) (1/2), f z ≠ 0)
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/8)) :
    Real.exp (Real.log (3/2) * loss M f x / (2*A)) ≤ 4 := by
  let F := fun z : ℂ => M - Real.log ‖f z‖
  have sub := closedBall_subset_ball (x:=(c:ℂ)) (by norm_num : (1/2:ℝ)<3/4)
  have harm : HarmonicOnNhd F (closedBall (c:ℂ) (1/2)) := by
    intro z hz
    have t := ((hd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball) z (sub hz)
    exact (harmonicAt_const M).sub (t.harmonicAt_log_norm (nz z hz))
  have pos (z : ℂ) (hz : z ∈ sphere (c:ℂ) (1/2)) : 0 ≤ F z := by
    have b := sphere_subset_closedBall hz
    have y := Real.log_le_log (norm_pos_iff.mpr (nz z b)) (hu z (ball_subset_closedBall (sub b)))
    rw [Real.log_exp] at y
    exact sub_nonneg.mpr y
  have p := Real.log_lt_log (Real.exp_pos _) hl
  rw [Real.log_exp] at p
  have a := Real.exp_lt_exp.mp (hl.trans_le (hu _ (mem_closedBall_self (by norm_num))))
  have r : 0 < A := by linarith
  have l : loss M f x ≤ 3*A := by
    refine (harmonic_three (by norm_num : (0:ℝ)<1/2) harm pos
      (z:=(x:ℂ)) (by linarith [real_interval_radius hc hx])).trans ?_
    unfold F
    linarith
  have g : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  calc
    _ ≤ Real.exp (2*Real.log (3/2)) := by
      apply Real.exp_monotone
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    _ = (3/2:ℝ)^2 := by rw [two_mul,Real.exp_add,Real.exp_log (by norm_num),sq]
    _ ≤ _ := by norm_num

/-- Removing one zero raises the lower bound at the center and
costs at most one real logarithmic singularity on the interval. -/
theorem zero_bound {c M A : ℝ} {f : ℂ → ℂ} (hc : |c| ≤ 1/8)
    (hd : DifferentiableOn ℂ f (closedBall (c:ℂ) (3/4)))
    (hu : ∀ z ∈ closedBall (c:ℂ) (3/4), ‖f z‖ ≤ Real.exp M)
    (hl : Real.exp (M-A) < ‖f c‖)
    {w : ℂ} (hw : w ∈ closedBall (c:ℂ) (1/2)) (zero : f w = 0) :
    Real.log (3/2) < A ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall (c:ℂ) (3/4)) ∧
      (∀ z ∈ closedBall (c:ℂ) (3/4), ‖g z‖ ≤ Real.exp M) ∧
      Real.exp (M-(A-Real.log (3/2))) < ‖g c‖ ∧
      ∀ᵐ x : ℝ ∂choiceMeasure, 0 < |x-w.re| ∧ loss M f x ≤ loss M g x - Real.log |x-w.re| := by
  have a := norm_pos_iff.mp ((Real.exp_pos _).trans hl)
  have ne : w ≠ (c:ℂ) := fun e => a (e ▸ zero)
  have p := norm_sub_pos_iff.mpr ne
  have b := mem_closedBall_iff_norm.mp hw
  obtain ⟨g,d,u,center,eq⟩ := disk_division (R:=3/4)
    (mem_ball_iff_norm.mpr (by linarith)) ne zero hd hu
  have l : Real.exp (M-(A-Real.log (3/2))) < ‖g c‖ := by
    rw [← sub_add,Real.exp_add,Real.exp_log (by norm_num),center]
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hl ((le_div_iff₀ p).mpr (by linarith))
      (by norm_num) (norm_nonneg _)
  have gap := Real.exp_lt_exp.mp (l.trans_le (u _ (mem_closedBall_self (by norm_num))))
  refine ⟨by linarith,g,d,u,l,?_⟩
  have z := (integral_loss hc g d u l.le).1
  filter_upwards [z,choiceMeasure.ae_ne w.re,ae_restrict_mem measurableSet_Ioc] with x h hx t
  have ne' : (x:ℂ) ≠ w := fun e => hx (congrArg Complex.re e)
  have pos := abs_pos.mpr (sub_ne_zero.mpr hx)
  have low := norm_pos_iff.mpr h.1
  have ub : ‖g x‖ ≤ ‖f x‖ / |x-w.re| := by
    rw [eq _ ne',div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (factor_real b (real_interval_radius hc t) hx) (norm_nonneg _)
  have fp : 0 < ‖f x‖ := by
    exact (mul_pos low pos).trans_le ((le_div_iff₀ pos).mp ub)
  have q := Real.log_le_log low ub
  rw [Real.log_div fp.ne' pos.ne'] at q
  unfold loss
  exact ⟨pos,by linarith⟩

/-- Exponential integrability of the log deficit with no rounding
term in the exponent. A strict deficit is used in the induction. -/
theorem exponential_loss {c M A : ℝ} {f : ℂ → ℂ} (hc : |c| ≤ 1/8)
    (hd : DifferentiableOn ℂ f (closedBall (c:ℂ) (3/4)))
    (hu : ∀ z ∈ closedBall (c:ℂ) (3/4), ‖f z‖ ≤ Real.exp M)
    (hl : Real.exp (M-A) < ‖f c‖) :
    Integrable (fun x => Real.exp (Real.log (3/2)*loss M f x/(2*A))) choiceMeasure ∧
    (∫ x, Real.exp (Real.log (3/2)*loss M f x/(2*A)) ∂choiceMeasure) ≤ 4 := by
  let s := Real.log (3/2)
  have sp : 0 < s := Real.log_pos (by norm_num)
  suffices core : ∀ k : ℕ, ∀ (A : ℝ), A ≤ k*s → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (closedBall (c:ℂ) (3/4)) →
      (∀ z ∈ closedBall (c:ℂ) (3/4), ‖f z‖ ≤ Real.exp M) →
      Real.exp (M-A) < ‖f c‖ →
      Integrable (fun x => Real.exp (s*loss M f x/(2*A))) choiceMeasure ∧
      (∫ x, Real.exp (s*loss M f x/(2*A)) ∂choiceMeasure) ≤ 4 from
    core ⌈A/s⌉₊ A ((div_le_iff₀ sp).mp (Nat.le_ceil _)) f hd hu hl
  intro k
  induction k with
  | zero =>
    intro B b g _ u l
    have q := Real.exp_lt_exp.mp (l.trans_le (u _ (mem_closedBall_self (by norm_num))))
    push_cast at b
    linarith
  | succ k ih =>
    intro B b g d u l
    have j := (integral_loss hc g d u l.le).2.1
    have m := Real.continuous_exp.comp_aestronglyMeasurable
      (((j.const_mul s).div_const (2*B)).aestronglyMeasurable)
    by_cases nz : ∀ z ∈ closedBall (c:ℂ) (1/2), g z ≠ 0
    · have le : ∀ᵐ x : ℝ ∂choiceMeasure, Real.exp (s * loss M g x / (2*B)) ≤ 4 :=
        (ae_restrict_mem measurableSet_Ioc).mono fun x hx => no_zero_bound hc d u l nz hx
      have t : Integrable (fun _ : ℝ => (4:ℝ)) choiceMeasure := integrable_const _
      have int := t.mono' m (le.mono fun x h => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact h)
      refine ⟨int,(integral_mono_ae int t le).trans ?_⟩
      rw [integral_const,smul_eq_mul]
      have v : choiceMeasure.real univ = 1/8 := by simp [Measure.real,Real.volume_Ioc]
      rw [v]
      norm_num
    push Not at nz
    obtain ⟨w,hw,h⟩ := nz
    obtain ⟨lt,r,dr,ur,lr,loss_le⟩ := zero_bound hc d u l hw h
    change s < B at lt
    push_cast at b
    obtain ⟨a,p⟩ := ih (B-s) (by linarith) r dr ur lr
    obtain ⟨i,e⟩ := projected_integral hc (mem_closedBall_iff_norm.mp hw)
    have bp := sp.trans lt
    refine combine_integrals a i p e
      (div_nonneg (sub_nonneg.mpr lt.le) bp.le) (div_nonneg sp.le bp.le)
      (by field_simp; ring) m ?_
    filter_upwards [loss_le] with x hx
    exact ⟨(Real.exp_pos _).le,split_exponential sp lt hx.1 hx.2⟩

/-- For a volume V the upper and lower estimates are exponential in V.
The exponent and the integral bound below are independent of V. -/
theorem volume_moment {c M a η V : ℝ} {f : ℂ → ℂ}
    (vp : 0 < V) (ep : 0 < η) (gap : 2*η*(M-a) < Real.log (3/2))
    (hc : |c| ≤ 1/8) (hd : DifferentiableOn ℂ f (closedBall (c:ℂ) (3/4)))
    (hu : ∀ z ∈ closedBall (c:ℂ) (3/4), ‖f z‖ ≤ Real.exp (M*V))
    (hl : Real.exp (a*V) ≤ ‖f c‖) :
    Integrable (fun x => Real.exp (η*(loss (M*V) f x / V))) choiceMeasure ∧
    (∫ x, Real.exp (η*(loss (M*V) f x / V)) ∂choiceMeasure) ≤ 4 := by
  have pp : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  let A := Real.log (3/2)*V/(2*η)
  have l : Real.exp (M*V-A) < ‖f c‖ := by
    refine lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) hl
    rw [sub_lt_comm]
    unfold A
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right gap vp]
  have e : (fun x => Real.exp (η*(loss (M*V) f x / V))) =
      (fun x => Real.exp (Real.log (3/2)*loss (M*V) f x/(2*A))) := by
    ext x
    congr 1
    unfold A
    field_simp
  rw [e]
  exact exponential_loss hc hd hu l

/-- Subexponential growth in the deficit supplies the square
integrability used in the vacuum-energy argument. -/
theorem energy_moment {μ : Measure ℝ} {H e : ℝ → ℝ} {C η : ℝ}
    (hi : Integrable (fun x => Real.exp (η*H x)) μ)
    (upper : (∫ x, Real.exp (η*H x) ∂μ) ≤ 4)
    (hm : AEStronglyMeasurable e μ)
    (growth : ∀ᵐ x ∂μ, |e x| ≤ C * Real.exp (η*H x/2)) :
    Integrable (fun x => e x^2) μ ∧ (∫ x, e x^2 ∂μ) ≤ 4*C^2 := by
  have major : ∀ᵐ x ∂μ, e x^2 ≤ C^2 * Real.exp (η*H x) := by
    filter_upwards [growth] with x h
    have a := pow_le_pow_left₀ (abs_nonneg (e x)) h 2
    rw [sq_abs,mul_pow,← Real.exp_nat_mul] at a
    push_cast at a
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  have i := hi.const_mul (C^2)
  have j := i.mono' (hm.pow 2) (major.mono fun x h => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h)
  refine ⟨j,(integral_mono_ae j i major).trans ?_⟩
  rw [integral_const_mul,mul_comm 4]
  exact mul_le_mul_of_nonneg_left upper (sq_nonneg _)

end Paper.Vacuum
end
