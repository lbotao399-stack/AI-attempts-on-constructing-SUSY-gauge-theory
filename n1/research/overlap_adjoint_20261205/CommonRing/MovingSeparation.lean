import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.NormedSpace.RCLike
import Mathlib.Analysis.SpecificLimits.Basic

/-! Moving smears that converge on every fixed field still detect vanishing. No a priori bound on the unknown coefficients. -/
noncomputable section
open Filter Topology Set
open scoped Filter
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {D : Type*} {p : Filter D} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem moving_probe {L : D → E →ₗ[ℂ] ℂ} {l : E →ₗ[ℂ] ℂ}
    (hl : ∀ x, Tendsto (fun n => L n x) p (𝓝 (l x)))
    {x : D → E} {v : E} (hx : Tendsto x p (𝓝 v)) :
    Tendsto (fun n => L n (x n)) p (𝓝 (l v)) := by
  let B := Module.finBasis ℂ E
  have h (f : E →ₗ[ℂ] ℂ) (w : E) : f w = ∑ i, B.coord i w * f (B i) := by
    simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using
      (congrArg f (B.sum_repr w)).symm
  rw [h l v]
  refine Tendsto.congr (fun n => (h (L n) (x n)).symm) ?_
  refine tendsto_finset_sum _ (fun i _ => ?_)
  exact (((B.coord i).continuous_of_finiteDimensional.tendsto _).comp hx).mul (hl _)

theorem moving_separation {I : Type*} (L : I → D → E →ₗ[ℂ] ℂ) (l : I → E →ₗ[ℂ] ℂ)
    (hl : ∀ i x, Tendsto (fun n => L i n x) p (𝓝 (l i x)))
    (detect : ∀ x, (∀ i, l i x = 0) → x = 0) (x : D → E)
    (small : ∀ i, Tendsto (fun n => L i n (x n)) p (𝓝 0)) :
    Tendsto x p (𝓝 0) := by
  letI := FiniteDimensional.proper ℂ E
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  by_contra h
  let R := p ⊓ 𝓟 {n | ε ≤ ‖x n‖}
  haveI : R.NeBot := by
    apply frequently_iff_neBot.mp
    simpa only [dist_zero_right,not_lt] using not_eventually.mp h
  have low : ∀ᶠ n in R, ε ≤ ‖x n‖ :=
    (show ∀ᶠ n in 𝓟 {n | ε ≤ ‖x n‖}, ε ≤ ‖x n‖ from
      eventually_principal.mpr (fun _ hx => hx)).filter_mono inf_le_right
  let z (n : D) : E := (‖x n‖ : ℂ)⁻¹ • x n
  have hz : ∀ᶠ n in R, z n ∈ Metric.sphere (0:E) 1 := by
    filter_upwards [low] with n hn
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.mp (he.trans_le hn))
  obtain ⟨w,hw,lim⟩ := (isCompact_sphere (0:E) 1).exists_mapClusterPt_of_frequently hz.frequently
  let r := comap z (𝓝 w) ⊓ R
  haveI : r.NeBot := neBot_inf_comap_iff_map'.mpr lim.clusterPt.neBot
  have le : r ≤ p := inf_le_right.trans inf_le_left
  have hlim : Tendsto z r (𝓝 w) := tendsto_iff_comap.mpr inf_le_left
  have zero (i) : Tendsto (fun n => L i n (z n)) r (𝓝 0) := by
    have he' := ((small i).mono_left le).norm.const_mul ε⁻¹
    rw [norm_zero,mul_zero] at he'
    refine squeeze_zero_norm' ?_ he'
    filter_upwards [low.filter_mono (show r ≤ R from inf_le_right)] with n hn
    dsimp only [z]
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ he hn) (norm_nonneg _)
  have eq : w = 0 := by
    apply detect
    intro i
    exact tendsto_nhds_unique (moving_probe (L := L i)
      (fun u => (hl i u).mono_left le) hlim) (zero i)
  simp [eq,Metric.mem_sphere] at hw

#print axioms XuGap.NativeSchwartz.moving_probe
#print axioms XuGap.NativeSchwartz.moving_separation
end XuGap.NativeSchwartz
