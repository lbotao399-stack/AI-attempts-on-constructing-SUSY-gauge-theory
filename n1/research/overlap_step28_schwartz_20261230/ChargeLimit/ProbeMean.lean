import ChargeLimit.ProbePoint

/-! Divide by the exact relative mass. The bound is uniform throughout the joint filter. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

variable (D : Expansion N c)

lemma integrated (hc : IsCutoff c) (hu : Joint u) (hv : Continuous v) (hz : Balanced v)
    (hb : 0 < β) (ht : t ≠ 0) (he : 0 < ε) (hC : 0 < C) (hk : 0 < κ)
    (hs : ∀ F, v F ^ 2 ≤ C * action 1 F)
    (hd : ∀ F, |D.change t F| ≤ action 1 F / 4 + κ/32 * t^2)
    (hl : Real.exp (-(2*(κ/32 * size β t))) ≤ D.relative β t)
    (hi : ∀ F, action 1 F ≤ 2*(κ*t^2) → |v F + t*u t F| ≤ (ε*|t|)*D.q t F) :
    |mean β c (raw D β t u v) / (t * D.relative β t)| ≤
      ε + half β c (tail D C κ β t u v) := by
  have hy := (Real.exp_pos _).trans_le hl
  rw [abs_div,abs_mul,abs_of_pos hy,div_le_iff₀ (by positivity)]
  let d := κ*t^2
  let w := fun F => raw D β t u v F - removed d v F
  have hw : Continuous w := (raw_cont D hu hv β t).sub (removed_cont d hv)
  have hm : mean β c w = mean β c (raw D β t u v) := by
    unfold w
    rw [Laplace.sub β c (raw_cont D hu hv β t) (removed_cont d hv),cancel hv hz,sub_zero]
  rw [← hm]
  apply (Laplace.mono hc β hw hw.abs (fun _ => le_rfl)).trans
  have h := compare hc hw.abs
    ((continuous_const (y:=ε*|t|)).mul (D.rel_cont β t))
    (tail_cont D hu hv C κ β t) (d:=|t| * D.relative β t)
    (fun F => pointwise D hb ht he hC hk (hs F) (hd F) hl (hi F))
  apply h.trans_eq
  change mean β c (fun F => (ε*|t|)*(D.q t F * Real.exp (D.increment β t F))) + _ = _
  rw [Laplace.scale_mean]
  unfold Expansion.relative
  ring

theorem negligible (hc : IsCutoff c) (hu : Joint u) (hu0 : u 0 1 = 0)
    (hv : Continuous v) (hz : Balanced v) (hC : 0 < C)
    (hs : ∀ F, v F^2 ≤ C * action 1 F) :
    Tendsto (fun p : ℝ × ℝ => mean p.1 c (raw D p.1 p.2 u v) / (p.2 * D.relative p.1 p.2))
      punctured (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨κ,hk,hi⟩ := inner D hc hu hu0 hC hs (half_pos hε)
  have he : 0 < κ/32 := by positivity
  have ht : ∀ᶠ p in punctured, p.2 ≠ 0 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [ht,pos.filter_mono puncture,(small.eventually hi).filter_mono puncture,
    (small.eventually (reserve D.toPhase he)).filter_mono puncture,
    (D.lower hc he).filter_mono puncture,
    ((tail_limit D hc hu hu0 hv hC hs κ).eventually
      (gt_mem_nhds (half_pos hε))).filter_mono puncture] with p ht hb hi' hd hl h
  rw [Real.dist_eq,sub_zero]
  refine (integrated D hc hu hv hz hb ht (half_pos hε) hC hk hs hd hl hi').trans_lt ?_
  linarith only [h]

end Insertion

end ChargeLimit.Thermal
