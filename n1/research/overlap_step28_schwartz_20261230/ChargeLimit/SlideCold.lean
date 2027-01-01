import ChargeLimit.SlideRegular

/-! Match the actual translated Taylor coefficients to the minimum of the Wilson quadratic form. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

lemma identify {f : Mark N} (hr : Joint (Taylor.rem f)) (hz : f 0 1 = 0)
    (hc : Tendsto (fun t => f t 1 / t^2) (𝓝[≠] 0) (𝓝 κ)) :
    Taylor.first f 1 = 0 ∧ Taylor.rem f 0 1 = κ := by
  have ht : Tendsto (fun t => t) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun t => Taylor.rem f t 1) (𝓝[≠] 0) (𝓝 (Taylor.rem f 0 1)) :=
    (hr.cont.tendsto _).comp (ht.prodMk_nhds tendsto_const_nhds)
  have h1 := (hc.sub h).mul ht
  rw [mul_zero] at h1
  have hs : Taylor.first f 1 = 0 := by
    apply tendsto_nhds_unique (show Tendsto (fun _ : ℝ => Taylor.first f 1)
      (𝓝[≠] (0:ℝ)) (𝓝 (Taylor.first f 1)) from tendsto_const_nhds)
    apply h1.congr'
    filter_upwards [self_mem_nhdsWithin] with t he
    have hn : t ≠ 0 := he
    rw [Taylor.exact_eq f t 1,hz]
    field_simp
    ring
  refine ⟨hs,tendsto_nhds_unique h ?_⟩
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with t he
  have hn : t ≠ 0 := he
  rw [Taylor.exact_eq f t 1,hz,hs,mul_zero,zero_add,zero_add,mul_div_cancel_left₀ _
    (pow_ne_zero _ hn)]

theorem cold (hP : Smooth P) (k : Tangent P A) :
    Taylor.first (deform P A energy) 1 = 0 ∧
      Taylor.rem (deform P A energy) 0 1 = Tree.effective A/16 := by
  refine identify (rem_cont hP A (energy_smooth _)) ?_ ?_
  · rw [a_zero k,Laplace.cold]
  exact (path_cost k).congr' (Eventually.of_forall fun t => by
    change _ = deform P A energy t 1 / t^2
    rw [deform_eq,field_one,energy_value]; rfl)

lemma min_rate (k : Tangent P A) (hε : 0 < ε) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ F,
    0 ≤ deform P A energy t F + (ε - Tree.effective A/16)*t^2 := by
  have he : Tree.effective A/4-4*ε < Tree.effective A/4 := by linarith
  have h := (Optimum.minimum_limit k).eventually (lt_mem_nhds he)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with t ht F
  by_cases hz : t = 0
  · subst t
    simp only [a_zero k,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
    exact Laplace.nonneg _ _
  have hm := (lt_div_iff₀ (sq_pos_of_ne_zero hz)).mp (ht hz)
  linarith only [hm,minimum P A t F]

end Model

end ChargeLimit.Thermal
