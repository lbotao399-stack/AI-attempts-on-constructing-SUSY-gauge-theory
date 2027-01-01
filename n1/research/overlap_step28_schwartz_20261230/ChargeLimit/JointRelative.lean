import ChargeLimit.JointEstimate

/-! A relative varying-volume limit for an arbitrary net of boundary tensors. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

theorem relative (hc : IsCutoff c) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {ι : Type} {l : Filter ι} {B : ι → ℝ} {n : ι → ℕ+}
      (A : (i : ι) → Tree.Links (n i)),
      Tendsto B l atTop →
      (∀ᶠ i in l, 0 < Forest.mass (A i) ∧ Forest.mass (A i) < δ) →
      Tendsto (fun i => ‖A i‖) l (𝓝 0) →
      Tendsto (fun i => (m (n i):ℝ) / (B i * Forest.mass (A i))) l (𝓝 0) →
      Tendsto (fun i =>
        (Laplace.rate (B i) c (Tree.lift (A i) 1) - Tree.effective (A i)/4) /
        Forest.mass (A i)) l (𝓝 0) := by
  obtain ⟨δ,C,K,hd,_,_,h⟩ := schur_estimate hc
  refine ⟨δ,hd,?_⟩
  intro ι l B n A hb hm ha ht
  have he := (ht.const_mul K).add (ha.const_mul C)
  rw [mul_zero,mul_zero,zero_add] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hb.eventually h,hm] with i hi hv
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hv.1,div_le_iff₀ hv.1]
  refine (hi (A i) hv.2).2.trans (le_of_eq ?_)
  rw [add_mul,div_mul_eq_div_div,mul_assoc K,div_mul_cancel₀ _ hv.1.ne']
  ring

end ChargeLimit.Gibbs
