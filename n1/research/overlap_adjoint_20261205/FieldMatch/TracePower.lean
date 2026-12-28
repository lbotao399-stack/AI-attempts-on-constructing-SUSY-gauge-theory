import TraceCauchy

/-!
# A positive average power and any fixed polynomial disk loss suffice

The two orders are independent. In particular the disk estimate need
not be a small error estimate. No rate is imposed on the boundary value.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {f : ℝ → Momentum → ℂ} {g : ℝ → ℂ} {w : Momentum}

def angular_integral_power (f : ℝ → Momentum → ℂ) : Prop :=
  ∃ (r : ℝ → Momentum → ℝ) (C δ : ℝ), 0 < δ ∧
    ∀ᶠ t in atTop, Integrable (r t) direction_law ∧
      (∀ᵐ v ∂direction_law, ‖f t v‖ ≤ r t v) ∧
      (∫ v, r t v ∂direction_law) ≤ C * Real.exp (-δ*t)

def angular_disk (f : ℝ → Momentum → ℂ) (w : Momentum) (g : ℝ → ℂ) : Prop :=
  ∃ (A N R : ℝ) (S : Set Momentum), 0 < R ∧ S ⊆ ball (0:Momentum) 1 ∧
    0 < volume.real S ∧ (∀ v ∈ S, 0 < v 0) ∧
    ∀ᶠ t in atTop, ∀ v ∈ S, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball 0 R) ∧
      (∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A * Real.exp (N*t)) ∧
      F 0 = g t ∧ ∀ u ∈ Ioo (0:ℝ) R, F u = f t (radial ((1/2:ℝ) • w + u • v))

theorem trace_exponential {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ => Real.exp (a*t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).mpr tendsto_id)

theorem power_sparse (h : angular_integral_power f) :
    ∃ η : ℝ, 0 < η ∧ sparse_directions (fun t => Real.exp (-η*t)) f := by
  obtain ⟨r,C,δ,hd,b⟩ := h
  let η := δ/8
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η,hp,sparse_integral (r := r) ?_ (b.mono fun _ a => ⟨a.1,a.2.1⟩)⟩
  have u := (trace_exponential (show 4*η-δ < 0 by unfold η; linarith)).const_mul C
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [b] with t h
    exact mul_nonneg (by positivity)
      (integral_nonneg_of_ae (h.2.1.mono fun _ e => (norm_nonneg _).trans e))
  filter_upwards [b] with t h
  refine (mul_le_mul_of_nonneg_left h.2.2 (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_neg,mul_left_comm,← Real.exp_add]
  push_cast
  ring_nf

theorem analytic_jet (h : angular_disk f w g) {η : ℝ} (hp : 0 < η) :
    trace_jet (fun t => Real.exp (-η*t)) f w g := by
  obtain ⟨A,N,R,S,hr,sm,lg,_,d⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (N/η))
  have np : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  have d₁ : N < (n : ℝ)*η := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  obtain ⟨C,_,bound⟩ := disk_jet n hr
  refine ⟨n,fun t => C*(A * Real.exp (N*t)),S,np,sm,lg,?_,?_⟩
  · have u := (trace_exponential (show N-(n:ℝ)*η < 0 by linarith)).const_mul (C*A)
    rw [mul_zero] at u
    apply u.congr'
    filter_upwards with t
    rw [← Real.exp_nat_mul,mul_assoc C A,mul_assoc,mul_assoc,← Real.exp_add]
    ring_nf
  have h₀ := (trace_exponential (neg_neg_of_pos hp)).const_mul (n:ℝ)
  rw [mul_zero] at h₀
  filter_upwards [d,h₀.eventually (gt_mem_nhds (half_pos hr))] with t ht hb
  intro v hv
  obtain ⟨F,hF,b,e,a⟩ := ht v hv
  refine ⟨_,bound F _ _ hb hF b,?_,?_⟩
  · simpa only [iteratedDeriv_zero,Complex.ofReal_zero] using e
  intro u hu
  rw [iteratedDeriv_zero]
  exact a u ⟨hu.1,lt_of_le_of_lt hu.2 (lt_trans hb (half_lt_self hr))⟩

theorem disk_trace (hw : ‖w‖ = 1) (a : angular_integral_power f)
    (d : angular_disk f w g) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨η,hη,h⟩ := power_sparse a
  exact angular_trace hw (Eventually.of_forall fun _ => Real.exp_pos _)
    (trace_exponential (neg_neg_of_pos hη)) h (analytic_jet d hη)

#print axioms XuGap.EnergyUnits.trace_exponential
#print axioms XuGap.EnergyUnits.power_sparse
#print axioms XuGap.EnergyUnits.analytic_jet
#print axioms XuGap.EnergyUnits.disk_trace

end EnergyUnits
end XuGap
