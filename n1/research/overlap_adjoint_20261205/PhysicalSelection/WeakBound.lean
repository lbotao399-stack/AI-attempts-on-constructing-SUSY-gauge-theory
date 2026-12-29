import CommonRing.MovingSeparation
import CommonRing.TotalEntries

/-! For a finite space of counterterms a uniform bound in the quotient and
pointwise convergence on total probes imply weak convergence on the full
space. The counterterms paying the bound need not be those in the probes. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2500000

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w : I → H) (total : Dense (↑(Submodule.span ℂ (range w)) : Set H))

include total in
theorem total_detects (x : H) (h : ∀ i, ⟪w i,x⟫_ℂ = 0) : x = 0 := by
  apply total.eq_zero_of_inner_right (𝕜 := ℂ)
  rintro ⟨z,hz⟩
  change ⟪z,x⟫_ℂ = 0
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact h i
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
  | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]

variable (x : ℝ → H)
    (small : ∀ i, Tendsto (fun t => ⟪w i,x t⟫_ℂ) atTop (𝓝 0))
    (R : Submodule ℂ H) [FiniteDimensional ℂ R]

include total small in
theorem bounded_residual (C : ℝ)
    (bound : ∀ᶠ t in atTop, ∃ v : R, ‖x t - (v:H)‖ ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, ‖x t‖ ≤ B := by
  by_contra hn
  have hu (n : ℕ) : ∃ t, (n:ℝ) ≤ t ∧ (n:ℝ)+1 < ‖x t‖ ∧
      ∃ v : R, ‖x t - (v:H)‖ ≤ C := by
    have hf : ∃ᶠ t in atTop, (n:ℝ)+1 < ‖x t‖ := by
      by_contra h
      exact hn ⟨n+1,by positivity,by simpa only [not_lt] using not_frequently.mp h⟩
    obtain ⟨t,ht,ht',hp⟩ := (hf.and_eventually ((eventually_ge_atTop (n:ℝ)).and bound)).exists
    exact ⟨t,ht',ht,hp⟩
  choose t ht hlarge v hv using hu
  have htt : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  let d (n : ℕ) := ‖x (t n)‖
  have hd : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun n => le_trans (le_add_of_nonneg_right zero_le_one)
      (hlarge n).le) tendsto_natCast_atTop_atTop
  let a (n) : ℂ := (d n : ℂ)⁻¹
  let z (n) : R := a n • v n
  have ea (n) : ‖a n‖ = (d n)⁻¹ := by
    rw [show a n = _ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  have ha : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [ea]
    exact tendsto_inv_atTop_zero.comp hd
  have err : Tendsto (fun n => a n • x (t n) - (z n:H)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => ‖a n‖ * C) atTop (𝓝 0) by
      simpa only [norm_zero,zero_mul] using ha.norm.mul_const C)
    filter_upwards with n
    change ‖a n • x (t n) - a n • (v n:H)‖ ≤ _
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _)
  let L (i : I) := (innerSL ℂ (w i)).toLinearMap.comp R.subtype
  have hm (i) : Tendsto (fun n => L i (z n)) atTop (𝓝 0) := by
    have hi := (continuous_const.inner continuous_id :
      Continuous (fun u : H => ⟪w i,u⟫_ℂ)).continuousAt.tendsto.comp err
    simpa only [Function.comp_def,inner_sub_right,inner_smul_right,inner_zero_right,
      sub_sub_cancel,zero_mul,sub_zero] using (ha.mul ((small i).comp htt)).sub hi
  have hz := moving_separation (fun i (_ : ℕ) => L i) L (fun _ _ => tendsto_const_nhds)
    (fun v hh => Subtype.ext (total_detects w total v hh)) z hm
  have hv0 : Tendsto (fun n => (z n:H)) atTop (𝓝 0) := tendsto_subtype_rng.mp hz
  have he : Tendsto (fun n => ‖a n • x (t n)‖) atTop (𝓝 0) := by
    simpa only [sub_add_cancel,add_zero,norm_zero] using (err.add hv0).norm
  have ho : Tendsto (fun n => ‖a n • x (t n)‖) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr (fun n => ?_)
    have hp : 0 < d n := lt_trans (by positivity) (hlarge n)
    rw [norm_smul,ea]
    exact (inv_mul_cancel₀ hp.ne').symm
  exact zero_ne_one (tendsto_nhds_unique he ho)

#print axioms XuGap.NativeSchwartz.total_detects
#print axioms XuGap.NativeSchwartz.bounded_residual
end XuGap.NativeSchwartz
