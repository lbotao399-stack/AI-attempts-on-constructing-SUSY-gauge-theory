import ChargeLimit.RatioWidth
import ChargeLimit.RatioEstimate

/-! The physical one-loop bound in terms of the number of free links and the inverse coupling alone. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

theorem quantitative (hc : IsCutoff c) :
    ∃ δ r K : ℝ, 0 < δ ∧ 0 < r ∧ 0 < K ∧
    ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ+} (V : GaugeField N), linkSq chord V < δ → width N β ≤ r →
      0 < TreeHaar.density β c V ∧ 0 < Asymptotic.Gaussian.determinant (energy V) ∧
      |deviation β c V| ≤ K * errorScale N β ∧
      (0 < pf V → 0 < Thermal.Signed.density β c V ∧
        signedDeviation β c V = deviation β c V ∧
        |signedDeviation β c V| ≤ K * errorScale N β) := by
  obtain ⟨δ,r,a,b,d,hδ,hr,ha,hb,hd,h⟩ := estimate hc
  have hf := factor_pos hb hd
  refine ⟨δ,r/factor b d,a*factor b d+4,hδ,div_pos hr hf,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with β hβ hh
  intro N V hv hu
  have hp : 1 ≤ β := by linarith
  have he : β⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hh
  obtain ⟨hv₁,hv₂,hs,hm⟩ := hβ V hv
  have ht := scaled_tail N hb hd hp
  have h₁ := hm _ (mul_pos hf (width_pos N hp)) ((le_div_iff₀' hf).mp hu) (ht.trans he)
  have h₂ := mul_le_mul_of_nonneg_left (ht.trans (large_width N hp)) (by norm_num : (0:ℝ) ≤ 4)
  have bound : |deviation β c V| ≤ (a*factor b d+4) * errorScale N β := by
    apply h₁.trans
    refine (add_le_add le_rfl h₂).trans_eq ?_
    unfold errorScale
    ring
  refine ⟨hv₁,hv₂,bound,fun hpf => ?_⟩
  obtain ⟨hf',he'⟩ := hs hpf
  exact ⟨hf',he',he'.symm ▸ bound⟩

end ChargeLimit.Saddle
