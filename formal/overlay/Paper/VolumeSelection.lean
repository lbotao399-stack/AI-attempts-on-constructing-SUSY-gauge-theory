import Paper.LogMoment
import YM.CF.Vp929.Analysis.Pivot

/-! # One value of the coupling for countably many families

In the argument for (123.7) the lower point may depend on both the
period and the cutoff. Normal extraction is simultaneous in the period
and family. Apply Fatou to a single sum of exponential moments to keep
the periods common as well. The depth threshold may still vary. -/

noncomputable section
namespace Paper.Vacuum
open Complex ComplexConjugate Filter Function Metric Set Topology MeasureTheory InnerProductSpace
open YM.CF.VolumeRate
open scoped ENNReal
set_option maxHeartbeats 650000

/-- Polynomial weights allow a logarithmic loss in the family index. -/
theorem weights_sum : HasSum (fun j : ℕ => (1:ℝ)/((j+1)*(j+2))) 1 := by
  let f (j : ℕ) := (1:ℝ)/(j+1)
  have e : (fun j : ℕ => (1:ℝ)/((j+1)*(j+2))) = fun j => f j - f (j+1) := by
    ext j
    unfold f
    push_cast
    rw [add_assoc,show (1:ℝ)+1=2 by norm_num]
    field_simp
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (by intro j; positivity),e]
  simp only [Finset.sum_range_sub']
  have t : Tendsto f atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [f] using t.const_sub (f 0)

theorem common_subsequence {μ : Measure ℝ} {g : ℕ → ℝ → ℝ≥0∞}
    (m : ∀ i, AEMeasurable (g i) μ)
    (b : ∀ i, (∫⁻ x, g i x ∂μ) ≤ 4) :
    ∀ᵐ x ∂μ, ∃ (ψ : ℕ → ℕ) (A : ℝ), StrictMono ψ ∧ 0 < A ∧
      ∀ i, g (ψ i) x < ENNReal.ofReal A := by
  have d : (∫⁻ x, liminf (fun i => g i x) atTop ∂μ) < ∞ := by
    refine lt_of_le_of_lt ((lintegral_liminf_le' m).trans ?_) (by norm_num : (4:ℝ≥0∞) < ∞)
    exact liminf_le_of_frequently_le' (Frequently.of_forall b)
  have ml : AEMeasurable (fun x => liminf (fun i => g i x) atTop) μ := by
    simp_rw [liminf_eq_iSup_iInf_of_nat']
    exact .iSup fun _ => .iInf fun _ => m _
  filter_upwards [ae_lt_top' ml d.ne] with x hx
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hx.ne
  obtain ⟨ψ,p,q⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h:=hn))
  refine ⟨ψ,n,p,?_,fun i => by rw [ENNReal.ofReal_natCast]; exact q i⟩
  rw [← ENNReal.ofReal_pos,ENNReal.ofReal_natCast]
  exact bot_le.trans_lt (q 0)

/-- Select periods once for all the families. Each period that
is selected satisfies every bound, including those for large j. -/
theorem simultaneous_moments {μ : Measure ℝ} (u : ℕ → ℕ → ℝ → ℝ)
    (nn : ∀ j i, ∀ᵐ x ∂μ, 0 ≤ u j i x)
    (m : ∀ j i, Integrable (u j i) μ)
    (b : ∀ j i, (∫ x, u j i x ∂μ) ≤ 4) :
    ∀ᵐ x ∂μ, ∃ (ψ : ℕ → ℕ) (A : ℝ), StrictMono ψ ∧ 0 < A ∧
      ∀ j i, u j (ψ i) x < A*((j+1)*(j+2)) := by
  let w (j : ℕ) := (1:ℝ)/((j+1)*(j+2))
  have p (j) : 0 ≤ w j := by unfold w; positivity
  let term (i j : ℕ) (x : ℝ) :=
    ENNReal.ofReal (w j) * ENNReal.ofReal (u j i x)
  have t (i j) : AEMeasurable (term i j) μ :=
    aemeasurable_const.mul (m j i).aemeasurable.ennreal_ofReal
  let g (i : ℕ) (x : ℝ) := ∑' j, term i j x
  have q (i) : (∫⁻ x, g i x ∂μ) ≤ 4 := by
    unfold g
    rw [lintegral_tsum (t i)]
    calc
      _ ≤ ∑' j, ENNReal.ofReal (w j)*ENNReal.ofReal 4 := by
        apply ENNReal.tsum_le_tsum
        intro j
        unfold term
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (m j i) (nn j i)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (b j i)) _
      _ = _ := by
        rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg p weights_sum.summable,
          weights_sum.tsum_eq]
        norm_num
  filter_upwards [common_subsequence (fun i => .tsum (t i)) q] with x hx
  obtain ⟨ψ,A,hψ,ap,v⟩ := hx
  refine ⟨ψ,A,hψ,ap,fun j i => ?_⟩
  have e : term (ψ i) j x < ENNReal.ofReal A := (ENNReal.le_tsum j).trans_lt (v i)
  unfold term at e
  rw [← ENNReal.ofReal_mul (p j)] at e
  have z := (ENNReal.ofReal_lt_ofReal_iff'.mp e).1
  unfold w at z
  rw [one_div,inv_mul_eq_div] at z
  exact (div_lt_iff₀ (by positivity)).mp z

theorem inner_disk {x : ℝ} (p : |x| ≤ 1/8) :
    (x:ℂ) ∈ ball (0:ℂ) (9/10) := by
  rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
  linarith

/-- The real point may move with the cutoff. Extract a convergent
subsequence of those points only to prove the bound on the limit. -/
theorem retain_lower {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℝ}
    (t : TendstoUniformlyOn F g atTop (closedBall 0 (9/10)))
    (d : DifferentiableOn ℂ g (ball 0 (9/10)))
    (h : ∀ᶠ n in atTop, ∃ x : ℝ, |x| ≤ 1/8 ∧ a ≤ ‖F n x‖) :
    ∃ y : ℝ, |y| ≤ 1/8 ∧ a ≤ ‖g y‖ := by
  obtain ⟨σ,p,q⟩ := extraction_of_frequently_atTop h.frequently
  choose x u b using q
  obtain ⟨y,hy,τ,v,w⟩ := isCompact_Icc.tendsto_subseq (x:=x)
    (fun i => abs_le.mp (u i))
  have z := abs_le.mpr hy
  refine ⟨y,z,?_⟩
  have r := (p.comp v).tendsto_atTop
  have m : TendstoUniformlyOn (F ∘ (σ ∘ τ)) g atTop (closedBall 0 (9/10)) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε εp =>
      r.eventually (Metric.tendstoUniformlyOn_iff.mp t ε εp)
  have n := d.differentiableAt (isOpen_ball.mem_nhds (inner_disk z))
  have a' := (Complex.continuous_ofReal.tendsto y).comp w
  have l := m.tendsto_comp n.continuousAt.continuousWithinAt
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ a'
      (Eventually.of_forall fun i => ball_subset_closedBall (inner_disk (u (τ i)))))
  exact ge_of_tendsto l.norm (Eventually.of_forall fun i => b (τ i))

/-- One cutoff sequence for every period and every family. Keep the
limiting functions as outputs, including the moment and nonzero bounds. -/
theorem normal_moments (V : ℕ → ℕ → ℝ) (vp : ∀ j i, 0 < V j i)
    (M a η : ℕ → ℝ) (ep : ∀ j, 0 < η j)
    (gap : ∀ j, 2*η j*(M j-a j) < Real.log (3/2))
    (F : ℕ → ℕ → ℕ → ℂ → ℂ)
    (h : ∀ j i, ∀ᶠ n in atTop, DifferentiableOn ℂ (F j i n) (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, ‖F j i n z‖ ≤ Real.exp (M j*V j i)) ∧
      ∃ y : ℝ, |y| ≤ 1/8 ∧ Real.exp (a j*V j i) ≤ ‖F j i n y‖) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℕ → ℂ → ℂ), StrictMono φ ∧ ∀ j i,
      TendstoUniformlyOn (F j i ∘ φ) (g j i) atTop (closedBall 0 (9/10)) ∧
      DifferentiableOn ℂ (g j i) (ball 0 (9/10)) ∧
      (∀ z ∈ closedBall (0:ℂ) (9/10), ‖g j i z‖ ≤ Real.exp (M j*V j i)) ∧
      (∀ᵐ x : ℝ ∂choiceMeasure, g j i x ≠ 0) ∧
      Integrable (fun x => Real.exp (η j*(loss (M j*V j i) (g j i) x/V j i))) choiceMeasure ∧
      (∫ x, Real.exp (η j*(loss (M j*V j i) (g j i) x/V j i)) ∂choiceMeasure) ≤ 4 := by
  obtain ⟨φ,q,w⟩ := normal_subseq (ι:=ℕ × ℕ) (r:=9/10) (R:=1) (by norm_num)
    (fun p => F p.1 p.2) (fun p => Real.exp (M p.1*V p.1 p.2)) (fun _ => (Real.exp_pos _).le)
    (fun p => (h p.1 p.2).mono fun _ c => ⟨c.1,c.2.1⟩)
  choose g t d u using w
  refine ⟨φ,fun j i => g (j,i),q,fun j i => ⟨t _,d _,u _,?_⟩⟩
  obtain ⟨y,b,l⟩ := retain_lower (t (j,i)) (d (j,i))
    (q.tendsto_atTop.eventually ((h j i).mono fun _ p => p.2.2))
  have inside : closedBall (y:ℂ) (3/4) ⊆ ball (0:ℂ) (9/10) := by
    intro z hz
    refine mem_ball.mpr ((dist_triangle z (y:ℂ) 0).trans_lt ?_)
    rw [dist_zero_right,norm_real,Real.norm_eq_abs]
    linarith [mem_closedBall.mp hz]
  have v := (d (j,i)).mono inside
  have bound := fun z hz => u (j,i) z (ball_subset_closedBall (inside hz))
  have nz := (integral_loss b _ v bound l).1
  exact ⟨nz.mono fun _ p => p.1,volume_moment (vp j i) (ep j) (gap j) b v bound l⟩

/-- A strict moment bound leaves room to pass back to finite cutoffs
without the factor 1/2 in the original estimate. -/
theorem finite_threshold {V η A M : ℝ} {F : ℕ → ℂ} {z : ℂ}
    (vp : 0 < V) (ep : 0 < η) (z0 : z ≠ 0)
    (t : Tendsto F atTop (𝓝 z))
    (h : Real.exp (η*((M*V - Real.log ‖z‖)/V)) < A) :
    Real.exp ((M-Real.log A/η)*V) < ‖z‖ ∧
    ∀ᶠ n in atTop, Real.exp ((M-Real.log A/η)*V) < ‖F n‖ := by
  have r := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp,mul_comm,← lt_div_iff₀ ep, div_lt_iff₀ vp] at r
  have l : Real.exp ((M-Real.log A/η)*V) < ‖z‖ := by
    rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.mpr z0)]
    linarith
  exact ⟨l,t.norm.eventually (lt_mem_nhds l)⟩

/-- A common cutoff subsequence, then a common period subsequence at
almost every argument. The depth threshold still depends on the period
and the family. No independence among the families is assumed. -/
theorem simultaneous_selection (V : ℕ → ℕ → ℝ) (vp : ∀ j i, 0 < V j i)
    (M a η : ℕ → ℝ) (ep : ∀ j, 0 < η j)
    (gap : ∀ j, 2*η j*(M j-a j) < Real.log (3/2))
    (F : ℕ → ℕ → ℕ → ℂ → ℂ)
    (h : ∀ j i, ∀ᶠ n in atTop, DifferentiableOn ℂ (F j i n) (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, ‖F j i n z‖ ≤ Real.exp (M j*V j i)) ∧
      ∃ y : ℝ, |y| ≤ 1/8 ∧ Real.exp (a j*V j i) ≤ ‖F j i n y‖) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℕ → ℂ → ℂ), StrictMono φ ∧
      (∀ j i, TendstoUniformlyOn (F j i ∘ φ) (g j i) atTop (closedBall 0 (9/10)) ∧
        DifferentiableOn ℂ (g j i) (ball 0 (9/10))) ∧
      ∀ᵐ x : ℝ ∂choiceMeasure, ∃ (ψ : ℕ → ℕ) (A : ℝ), StrictMono ψ ∧ 0 < A ∧
        ∀ j i, let rate := M j - Real.log (A*((j+1)*(j+2)))/η j
               Real.exp (rate*V j (ψ i)) < ‖g j (ψ i) x‖ ∧
               ∀ᶠ n in atTop, Real.exp (rate*V j (ψ i)) < ‖F j (ψ i) (φ n) x‖ := by
  obtain ⟨φ,g,q,w⟩ := normal_moments V vp M a η ep gap F h
  refine ⟨φ,g,q,fun j i => ⟨(w j i).1,(w j i).2.1⟩,?_⟩
  let u (j i : ℕ) (x : ℝ) := Real.exp (η j*(loss (M j*V j i) (g j i) x/V j i))
  have a := simultaneous_moments u (fun _ _ => Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (fun j i => (w j i).2.2.2.2.1) (fun j i => (w j i).2.2.2.2.2)
  have z : ∀ᵐ x : ℝ ∂choiceMeasure, ∀ j i, g j i x ≠ 0 :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (w j i).2.2.2.1
  filter_upwards [a,z,ae_restrict_mem measurableSet_Ioc] with x hx nx tx
  obtain ⟨ψ,A,r,p,l⟩ := hx
  refine ⟨ψ,A,r,p,fun j i => ?_⟩
  have t := (w j (ψ i)).1.tendsto_at
    (ball_subset_closedBall (inner_disk ((abs_of_pos tx.1).trans_le tx.2)))
  exact finite_threshold (vp j _) (ep j) (nx j _) t (l j i)

end Paper.Vacuum
end
