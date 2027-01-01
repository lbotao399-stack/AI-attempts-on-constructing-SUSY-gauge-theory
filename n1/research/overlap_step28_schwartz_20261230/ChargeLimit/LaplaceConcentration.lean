import ChargeLimit.LaplaceMoment

/-! Vanishing after multiplication by powers of beta. Concentration applies also to derivatives of a cutoff, with no logarithmic derivative at its zeros. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {f g : Links (Free N) → ℝ} {k : ℕ}

theorem vanish (hc : IsCutoff c) (hf : Continuous f) (hk : Vanishes k f) :
    Tendsto (fun β : ℝ => β^k * mean β c f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := bound_pos hc N k
  let η := ε / 2 / bound c N k
  have hη : 0 < η := by unfold η; positivity
  have he : η * bound c N k = ε/2 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨M,hM,h⟩ := global_bound hf hk hη
  let g := fun F => η * power N k F + M * power N (k+1) F
  have hu : Continuous (fun F => η * power N k F) := continuous_const.mul (power_cont N k)
  have hv : Continuous (fun F => M * power N (k+1) F) := continuous_const.mul (power_cont N (k+1))
  filter_upwards [moment hc N k,moment hc N (k+1),eventually_gt_atTop 0,
    eventually_gt_atTop (M * bound c N (k+1)/(ε/2))] with β h0 h1 hb ht
  have ht' : M * bound c N (k+1) / β < ε/2 :=
    (div_lt_iff₀ hb).mpr ((div_lt_iff₀ (half_pos hε)).mp ht |>.trans_eq (mul_comm _ _))
  have hj : |mean β c f| ≤ mean β c g := mono hc β hf (hu.add hv) h
  change |mean β c f| ≤ mean β c (fun F => η * power N k F + M * power N (k+1) F) at hj
  rw [add _ _ hu hv,scale_mean,scale_mean] at hj
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (pow_pos hb k)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj (pow_pos hb _).le)
  calc
    _ = η * (β^k * mean β c (power N k)) +
        M * (β^(k+1) * mean β c (power N (k+1))) / β := by
      rw [pow_succ]
      field_simp
    _ ≤ η * bound c N k + M * bound c N (k+1) / β :=
      add_le_add (mul_le_mul_of_nonneg_left h0 hη.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM) hb.le)
    _ < _ := by linarith only [he,ht']

theorem concentrate (hc : IsCutoff c) (hf : Continuous f) :
    Tendsto (fun β => mean β c f) atTop (𝓝 (f 1 / prefactor c (1 : GaugeField N) 1)) := by
  let v := f 1 / prefactor c (1 : GaugeField N) 1
  let g := fun F => v * prefactor c (1 : GaugeField N) F
  have hg : Continuous g := continuous_const.mul (pre_cont hc _)
  have he : f 1 - g 1 = 0 := by rw [show g 1 = _ from div_mul_cancel₀ (f 1) (pre_pos hc N).ne',sub_self]
  have hs : Continuous (fun F => f F - g F) := hf.sub hg
  have h := vanish hc hs (vanishes_zero hs he)
  simp only [pow_zero,one_mul,sub _ _ hf hg] at h
  have h' := h.add_const v
  simp only [g,scale_mean,pre_mean _ hc,mul_one,sub_add_cancel,zero_add] at h'
  exact h'

end ChargeLimit.Laplace
