-- SPDX-License-Identifier: Apache-2.0
import YM.Extraction.Tame
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace OctoberRecovery
open Function Set Filter Metric YM.Extraction
open scoped Topology

private theorem meets_point {X : Type*} [MetricSpace X] {U : Set X} {F : ℕ → X → ℂ} {g : X → ℂ}
    (H : Meets U F g) (x : X) (hx : x ∈ U) : Tendsto (fun k => F k x) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (H.uniform {x} (singleton_subset_iff.mpr hx) isCompact_singleton ε hε).mono fun _ hi => hi x (mem_singleton x)

private theorem slope_error {F D : ℝ → ℂ} {t η : ℝ} (ht : 0 < t)
    (hF : ∀ z ∈ Icc 0 t, HasDerivAt F (D z) z)
    (hD : ∀ z ∈ Icc 0 t, dist (D z) (D 0) ≤ η) :
    dist (t⁻¹ • (F t - F 0)) (D 0) ≤ η := by
  let H (s : ℝ) := F s - s • D 0
  have der (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt H (D s - D 0) s := by
    simpa only [one_smul,Pi.sub_def,H] using! (hF s hs).sub ((hasDerivAt_id' s).smul_const (D 0))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun z hz => (der z hz).hasDerivWithinAt)
    (fun z hz => by simpa only [dist_eq_norm] using hD z (Ico_subset_Icc_self hz)) t ⟨ht.le,le_rfl⟩
  have hb : ‖F t - F 0 - t • D 0‖ ≤ η*t := by
    simpa only [H,zero_smul,sub_zero,sub_right_comm (F t)] using h
  have eqn : t⁻¹ • (F t - F 0) - D 0 = t⁻¹ • (F t - F 0 - t • D 0) := by
    conv_rhs => rw [smul_sub,inv_smul_smul₀ ht.ne']
  rw [dist_eq_norm,eqn,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)

/-- Spatial equicontinuity of the direction derivatives and convergence of the
    preceding derivative identify the next derivative without extracting a new period order. -/
theorem directional_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {U : Set E} (hOpen : IsOpen U) (v : E) {F D : ℕ → E → ℂ} {g : E → ℂ}
    (base : Meets U F g) (osc : oscillation U D)
    (target : DifferentiableOn ℝ g U)
    (grad : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ᶠ k : ℕ in atTop,
      ∀ z ∈ K, DifferentiableAt ℝ (F k) z ∧ fderiv ℝ (F k) z v = D k z) :
    Meets U D (fun x => fderiv ℝ g x v) := by
  have converge (x : E) (hx : x ∈ U) : Tendsto (fun k => D k x) atTop (𝓝 (fderiv ℝ g x v)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/4
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨K,hK,hxi,hU⟩ := exists_compact_subset hOpen hx
    have hxK := interior_subset hxi
    obtain ⟨r,hr,hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hxi)
    obtain ⟨δ,hδ,hD⟩ := osc K hU hK η hη
    let γ (t : ℝ) := x + t • v
    have ray (t : ℝ) : HasDerivAt γ v t := by
      apply HasDerivAt.congr_deriv (((hasDerivAt_id' t).smul_const v).const_add x)
      simp
    have hz : γ 0 = x := by simp [γ]
    have d := ((target x hx).differentiableAt (hOpen.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray 0) hz.symm
    have lim : Tendsto (fun t : ℝ => t⁻¹ • (g (γ t) - g x)) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) := by
      simpa only [zero_add,Function.comp_apply,hz] using d.tendsto_slope_zero_right
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ < min r δ := by
      have h : Tendsto (fun t : ℝ => t*‖v‖) (𝓝[>] 0) (𝓝 0) := by
        have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul] using! hi.mul_const ‖v‖
      exact h.eventually (gt_mem_nhds (lt_min hr hδ))
    obtain ⟨t,ht,hsmall,hlimit⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (small.and (Metric.tendsto_nhds.mp lim η hη))).exists
    have near (s : ℝ) (hs : s ∈ Icc 0 t) : γ s ∈ K ∧ dist (γ s) x < δ := by
      have hdist : dist (γ s) x < min r δ := by
        rw [dist_eq_norm,show γ s-x=s • v by simp [γ],norm_smul,Real.norm_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt hsmall
      exact ⟨hR (mem_closedBall.mpr (hdist.le.trans (min_le_left ..))),hdist.trans_le (min_le_right ..)⟩
    have w := near t ⟨ht.le,le_rfl⟩
    let σ (k : ℕ) := t⁻¹ • (F k (γ t) - F k x)
    let σg := t⁻¹ • (g (γ t) - g x)
    have hσ : Tendsto σ atTop (𝓝 σg) := ((meets_point base _ (hU w.1)).sub (meets_point base x hx)).const_smul _
    filter_upwards [grad K hK hU,hD,Metric.tendsto_nhds.mp hσ η hη] with k hg hδk hq
    have price : dist (σ k) (D k x) ≤ η := by
      have deriv (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (F k ∘ γ) (D k (γ s)) s := by
        obtain ⟨hd,he⟩ := hg _ (near s hs).1
        rw [← he]; exact hd.hasFDerivAt.comp_hasDerivAt _ (ray s)
      have bound (s : ℝ) (hs : s ∈ Icc 0 t) : dist ((D k ∘ γ) s) ((D k ∘ γ) 0) ≤ η := by
        simpa only [Function.comp_apply,hz] using (hδk _ (near s hs).1 x hxK (near s hs).2).le
      simpa only [Function.comp_apply,hz,σ] using slope_error (F:=F k ∘ γ) (D:=D k ∘ γ) (η:=η) ht deriv bound
    apply (dist_triangle4 _ (σ k) σg _).trans_lt
    exact (add_le_add (add_le_add (dist_comm .. |>.trans_le price) hq.le) hlimit.le).trans_lt (by dsimp [η]; linarith)
  obtain ⟨w,hw⟩ := growFrom hOpen osc univ dense_univ (fun x hx => (converge x hx.2).cauchySeq)
  have eqn (x : E) (hx : x ∈ U) : w x = fderiv ℝ g x v := tendsto_nhds_unique (meets_point hw x hx) (converge x hx)
  refine ⟨hw.continuousOn.congr (fun x hx => (eqn x hx).symm),fun K hU hK ε hε => ?_⟩
  filter_upwards [hw.uniform K hU hK ε hε] with k hk x hx
  exact (eqn x (hU hx)) ▸ hk x hx

end OctoberRecovery
#print axioms OctoberRecovery.directional_step
