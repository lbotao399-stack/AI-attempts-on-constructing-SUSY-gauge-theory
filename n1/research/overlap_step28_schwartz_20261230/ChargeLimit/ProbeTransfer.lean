import ChargeLimit.ProbeMean

/-! A first-order insertion estimate with no relative-speed condition on the two limits. -/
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

variable (D : Expansion N c) {g : Mark N} {m : ℝ}

def ratio (g : Mark N) (β t : ℝ) :=
  mean β c (fun F => g t F * Real.exp (D.increment β t F)) / D.relative β t

theorem transfer (hc : IsCutoff c) (hu : Joint u) (hu0 : u 0 1 = 0) (hv : Continuous v)
    (hz : Balanced v) (hC : 0 < C) (hs : ∀ F, v F^2 ≤ C * action 1 F)
    (hg : ∀ t F, g t F = v F + t*u t F + (t*m)*D.q t F) :
    Tendsto (fun p : ℝ × ℝ => ratio D g p.1 p.2 / p.2) punctured (𝓝 m) := by
  have h := (negligible D hc hu hu0 hv hz hC hs).add_const m
  rw [zero_add] at h
  apply h.congr'
  have ht : ∀ᶠ p in punctured, p.2 ≠ 0 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [ht,(D.positive hc).filter_mono puncture] with p ht hy
  have he : (fun F => g p.2 F * Real.exp (D.increment p.1 p.2 F)) =
      fun F => raw D p.1 p.2 u v F + (p.2*m)*(D.q p.2 F * Real.exp (D.increment p.1 p.2 F)) := by
    funext F
    rw [hg,add_mul,mul_assoc (p.2*m)]
    rfl
  rw [ratio,he,Laplace.add _ _ (raw_cont D hu hv _ _)
    (show Continuous (fun F => (p.2*m)*(D.q p.2 F * Real.exp (D.increment p.1 p.2 F))) from
      continuous_const.mul (D.rel_cont p.1 p.2)),Laplace.scale_mean]
  change _ = (_ + (p.2*m) * D.relative p.1 p.2) / D.relative p.1 p.2 / p.2
  field_simp

end Insertion

end ChargeLimit.Thermal
