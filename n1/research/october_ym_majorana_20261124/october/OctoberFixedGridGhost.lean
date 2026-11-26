-- SPDX-License-Identifier: Apache-2.0
import OctoberBareBlochCube
import YM.Next.FREE_KERNELS.Bank

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Filter Set YM YM.Lattice YM.Exterior YM.Bloch YM.Laurent YM.Stationary YM.Stationary.Audience
open scoped Topology BigOperators

private theorem centered_grid_in_cube (n : Side) (p : Site n) :
    exileE.symm (fun i => (mon p i).re) ∈ boundsEarth := by
  change ∀ i,exileE (exileE.symm (fun j => (mon p j).re)) i ∈ Ioc (-Real.pi) Real.pi
  rw [exileE.apply_symm_apply]
  intro i
  rw [YM.Next.Free.mon_re n p i]
  obtain ⟨lower,upper⟩ := lift_centers p i
  have lo : -(n.val:ℝ)<2*(lift p i:ℝ) := by exact_mod_cast lower
  have hi : 2*(lift p i:ℝ)≤n.val := by exact_mod_cast upper
  constructor
  · apply (lt_div_iff₀ (side_pos n)).mpr
    linarith only [mul_lt_mul_of_pos_left lo Real.pi_pos]
  · apply (div_le_iff₀ (side_pos n)).mpr
    linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]

private theorem ghost_zero_mode {G : Gauge} (simple : G.Simple) (b : G.ColorIndex)
    {μ : ℝ} (hm : 0<μ) (small : μ≤1) : regulatedGhostJet b μ 0=0 := by
  have zeroTrace (t : ℝ) :
      (lowerJet (transverseGhost b) (fun _=>coring G μ) (0:Gaia) t).trace=0 := by
    rw [bare_ghost_bubble (transverseGhost b) b (0:Gaia) t μ hm small simple rfl rfl]
    simp [transverseGhost]
  unfold regulatedGhostJet
  simp_rw [zeroTrace]
  exact flare_oneZ _ (by decide)

/-- Every fixed source side has a regulator-independent bound on the raw ghost
    second derivative averaged over its complete Fourier grid, including zero. -/
theorem fixed_grid_ghost_bound {G : Gauge} (simple : G.Simple) (b : G.ColorIndex) (n : Side) :
    ∃ C : ℝ, 0≤C ∧ ∀ μ : ℝ,0<μ → μ≤1 →
      ‖shop n (fun k=>regulatedGhostJet b μ (exileE.symm (fun i=>(k i).re)))‖≤C := by
  obtain ⟨σ,M,H,hs,_,fees,bare,_⟩ := bare_wilson_awards G
  obtain ⟨A,hA,all⟩ := bare_all_cell_jet_bounds hs fees bare
  let x (p : Site n) := exileE.symm (fun i=>(mon p i).re)
  let C := (cents n)⁻¹ * ∑ p : Site n,A/‖x p‖^4
  have nonneg : 0≤C := by dsimp only [C]; positivity
  refine ⟨C,nonneg,?_⟩
  intro μ hm small
  have site (p : Site n) : ‖regulatedGhostJet b μ (x p)‖≤A/‖x p‖^4 := by
    by_cases zero : x p=0
    · rw [zero,ghost_zero_mode simple b hm small]
      simp
    have positive := norm_pos_iff.mpr zero
    apply ((all μ hm small b (x p) (centered_grid_in_cube n p)).2.2.2).trans
    apply div_le_div_of_nonneg_left hA (pow_pos positive 4)
    gcongr
    linarith
  unfold shop
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (cents_pos (m:=n)).le]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum fun p _=>site p))
    (inv_nonneg.mpr cents_pos.le)

/-- At fixed side, the logarithmic coefficient of the determinant-weighted
    regulated ghost bubble vanishes, with the original transverse Taylor weight. -/
theorem fixed_grid_ghost_log_zero {G : Gauge} (simple : G.Simple) (b : G.ColorIndex) (n : Side) :
    Tendsto (fun μ:ℝ => (1/2:ℝ)*
      (shop n (fun k=>regulatedGhostJet b μ (exileE.symm (fun i=>(k i).re)))).re/Real.log μ⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,bound⟩ := fixed_grid_ghost_bound simple b n
  have growth : Tendsto (fun μ:ℝ=>Real.log μ⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ (growth.const_div_atTop (C/2))
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
    (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    growth.eventually_gt_atTop 0] with μ pos small hl
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hl,abs_mul]
  apply div_le_div_of_nonneg_right _ hl.le
  have h := (Complex.abs_re_le_norm _).trans (bound μ pos small)
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),mul_comm,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.fixed_grid_ghost_bound
#print axioms OctoberRecovery.Stationary.fixed_grid_ghost_log_zero
