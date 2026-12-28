import TraceSamples

/-!
# A trace theorem with separate interior and boundary fields

Only the interior residual occurs in the angular estimate. The
boundary residual is specified independently. Their link is a
one-sided derivative estimate for the combined function.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → ℝ} {f : ℝ → Momentum → E} {g : ℝ → E} {w : Momentum}

def trace_jet (ρ : ℝ → ℝ) (f : ℝ → Momentum → E) (w : Momentum) (g : ℝ → E) : Prop :=
  ∃ (n : ℕ) (B : ℝ → ℝ) (S : Set Momentum), 0 < n ∧
    S ⊆ ball (0:Momentum) 1 ∧ 0 < volume.real S ∧
    Tendsto (fun t => B t * (ρ t)^n) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∀ v ∈ S, ∃ d : ℕ → ℝ → E,
      forward_jet d n (ρ t) (B t) ∧ d 0 0 = g t ∧
      ∀ u ∈ Ioc (0:ℝ) (n*ρ t), d 0 u = f t (radial ((1/2:ℝ) • w + u • v))

theorem angular_trace (hw : ‖w‖ = 1) (hp : ∀ᶠ t in atTop, 0 < ρ t)
    (hz : Tendsto ρ atTop (𝓝 0)) (h : sparse_directions ρ f)
    (a : trace_jet ρ f w g) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨n,B,S,_,hs,hm,cost,b⟩ := a
  have hx : ‖(1/2:ℝ) • w‖ = 1/2 := by rw [norm_smul,hw,mul_one,Real.norm_of_nonneg (by norm_num)]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε/2/2^n
  have ha : 0 < η := by unfold η; positivity
  have eq : 2^n * η = ε/2 := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hp,b,cost.eventually (gt_mem_nhds (half_pos he)),
    common_samples hx hp hz h n ha hs hm] with t ht hb hc hyv
  obtain ⟨v,hv,a⟩ := hyv
  obtain ⟨d,hd,h₀,plus⟩ := hb v hv
  have k (i : ℕ) (hi : i < n) : ‖d 0 (((i+1 : ℕ) : ℝ) * ρ t)‖ ≤ η := by
    have p : ((i+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
    rw [plus _ ⟨by positivity,mul_le_mul_of_nonneg_right p ht.le⟩]
    exact (a i hi).le
  rw [dist_zero_right,← h₀]
  exact (forward_bound n hd ht.le k).trans_lt (by linarith)

omit [NormedSpace ℝ E] in
theorem sparse_integral {r : ℝ → Momentum → ℝ}
    (a : Tendsto (fun t => ((ρ t)^4)⁻¹ * ∫ w, r t w ∂direction_law) atTop (𝓝 0))
    (b : ∀ᶠ t in atTop, Integrable (r t) direction_law ∧
        ∀ᵐ w ∂direction_law, ‖f t w‖ ≤ r t w) :
    sparse_directions ρ f := by
  letI := direction_prob
  intro ε he
  have c := a.div_const ε
  rw [zero_div] at c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) measureReal_nonneg) ?_
  filter_upwards [b] with t ht
  have nn : 0 ≤ᶠ[ae direction_law] r t :=
    ht.2.mono fun _ hw => (norm_nonneg _).trans hw
  have k := (le_div_iff₀' he).mpr (mul_meas_ge_le_integral_of_nonneg nn ht.1 ε)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ k) (by positivity)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (ht.2.mono fun _ hw a => le_trans a hw))

#print axioms XuGap.EnergyUnits.angular_trace
#print axioms XuGap.EnergyUnits.sparse_integral

end EnergyUnits
end XuGap
