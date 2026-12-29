import ObserverVariance

/-! A localized inequality on the event of small regular rank. The
constant applies to every size of probe roster, including size one. -/

noncomputable section
open Finset MeasureTheory Module XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 XuGap.PositiveHistory
open scoped ComplexConjugate
namespace XuGap.ObserverRank
set_option maxHeartbeats 1700000

theorem localized {m s : ℂ} {r h e d : ℝ}
    (hr : 0 ≤ r) (hs : ‖s‖ ≤ d)
    (ht : ∀ u : ℝ, 0 ≤ u → 2*u*(d-e) ≤ h+u^2*r) :
    ‖m‖^2/2 ≤ ‖s-m‖^2 + (r+1)*h + ‖m‖*e := by
  have hn : 0 < r+1 := by linarith
  have hb := ht (‖m‖/(2*(r+1))) (by positivity)
  have hb' : ‖m‖*(d-e) ≤ (r+1)*h + ‖m‖^2/4 := by
    have ht' := hb.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show r ≤ r+1 by linarith) (sq_nonneg _)))
    have h1 := mul_le_mul_of_nonneg_left ht' hn.le
    convert h1 using 1 <;> field_simp <;> ring
  have h2 := norm_sub_norm_le m s
  rw [norm_sub_rev] at h2
  have h3 := mul_le_mul_of_nonneg_left
    (show ‖m‖ ≤ d+‖s-m‖ by linarith) (norm_nonneg m)
  nlinarith [sq_nonneg (‖m‖/2-‖s-m‖)]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem small_rank_mean (ν : Measure Ω) [IsProbabilityMeasure ν] (A : Set Ω)
    (s : Ω → ℂ) (m : ℂ) (r : ℝ) (H E : Ω → ℝ)
    (ha : MeasurableSet A) (hr : 0 ≤ r)
    (hh : Integrable H ν) (he : Integrable E ν)
    (hs : Integrable (fun ω => ‖s ω-m‖^2) ν)
    (hp : ∀ ω, 0 ≤ H ω) (hq : ∀ ω, 0 ≤ E ω)
    (ht : ∀ ω ∉ A, ∀ u : ℝ, 0 ≤ u → 2*u*(‖s ω‖-E ω) ≤ H ω+u^2*r) :
    (1-ν.real A)*(‖m‖^2/2) ≤ (∫ ω, ‖s ω-m‖^2 ∂ν) +
      (r+1)*(∫ ω, H ω ∂ν) + ‖m‖*(∫ ω, E ω ∂ν) := by
  have hi : Integrable (Aᶜ.indicator (fun _ => ‖m‖^2/2)) ν :=
    (integrable_const _).indicator ha.compl
  have hg : Integrable (fun ω => ‖s ω-m‖^2+(r+1)*H ω) ν :=
    hs.add (hh.const_mul _)
  have hv : (∫ ω, Aᶜ.indicator (fun _ => ‖m‖^2/2) ω ∂ν) = (1-ν.real A)*(‖m‖^2/2) := by
    rw [integral_indicator ha.compl,setIntegral_const,measureReal_compl ha]
    simp [smul_eq_mul]
  rw [← hv,← integral_const_mul,← integral_const_mul,← integral_add hs (hh.const_mul _),
    ← integral_add hg (he.const_mul _)]
  refine integral_mono hi (hg.add (he.const_mul _)) ?_
  intro ω
  by_cases ho : ω ∈ A
  · rw [Set.indicator_of_not_mem (show ω ∉ Aᶜ by simpa only [Set.mem_compl_iff,not_not] using ho)]
    simp only [Pi.add_apply]
    have := hp ω
    have := hq ω
    positivity
  · rw [Set.indicator_of_mem (show ω ∈ Aᶜ from ho)]
    exact localized hr le_rfl (ht ω ho)

variable {ι : Type*} [Fintype ι] (r : ℕ) (s : ActualU1ResidualStage)
  (μ : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  (f g : Ω → ι → s.reference.slots → ℂ) (κ δ : ℝ)

def signed (ω : Ω) := ∑ i, rawPair (links ω) s.mass (f ω i) (g ω i)

omit [MeasurableSpace Ω] in
theorem low_rank_local (ω : Ω) (hω : ω ∉ rankEvent r s links κ δ)
    (u : ℝ) (hu : 0 ≤ u) :
    2*u*(‖signed s links f g ω‖ -
      remainder s links f g κ ((s.reference.spacing*δ)^2) ω) ≤
      quadratic s links f g ω + u^2*r := by
  have hdim : finrank ℂ (LinearMap.range (band (links ω)
      ((s.reference.spacing*κ)^2) ((s.reference.spacing*δ)^2))) ≤ r :=
    le_of_not_gt hω
  have hb : ‖signed s links f g ω‖ ≤ observation s links f g ω := by
    rw [observable_diagonal]
    exact norm_sum_le _ _
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hb le_rfl) (by positivity : 0 ≤ 2*u)).trans ?_
  apply band_test (links ω) ((s.reference.spacing*κ)^2) ((s.reference.spacing*δ)^2)
    (tests (f ω)) (propagators (links ω) s.mass (g ω)) hu
  exact_mod_cast (Submodule.finrank_map_le _ _).trans hdim

#print axioms XuGap.ObserverRank.localized
#print axioms XuGap.ObserverRank.small_rank_mean
#print axioms XuGap.ObserverRank.low_rank_local

end XuGap.ObserverRank
