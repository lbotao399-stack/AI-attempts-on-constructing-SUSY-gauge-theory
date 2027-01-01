import ChargeLimit.JetLogLimit

/-! Both iterated limits and the joint limit for the logarithmic second variation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

variable {Z : ℝ → ℝ → ℝ} {z L g : ℝ → ℝ} {b v : ℝ}

theorem Expansion.logs (h : Expansion Z)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun β => Z β t) atTop (𝓝 (z t)))
    (hp : 0 < z 0) (h₀ : ∀ᶠ t : ℝ in 𝓝 0, ∀ β : ℝ, 0 < β → 0 < Z β t)
    (hl : ∀ᶠ β : ℝ in atTop, Tendsto (changeLog (Z β)) (𝓝[≠] 0) (𝓝 (L β))) :
    ∃ v : ℝ, Tendsto L atTop (𝓝 v) ∧ Tendsto (changeLog z) (𝓝[≠] 0) (𝓝 v) ∧
      Tendsto (fun p => changeLog (Z p.1) p.2) Thermal.punctured (𝓝 v) := by
  have hc := hz.self_of_nhds
  have he : ∀ᶠ β : ℝ in atTop,
      Tendsto (quotient (Z β)) (𝓝[≠] 0) (𝓝 (-L β*Z β 0)) := by
    filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with β hh hb
    exact from_log (h₀.self_of_nhds β hb)
      ((h₀.filter_mono nhdsWithin_le_nhds).mono fun _ h => h β hb) hh
  have hg : ∀ᶠ t : ℝ in 𝓝[≠] 0, Tendsto (fun β => quotient (Z β) t) atTop (𝓝 (quotient z t)) :=
    (hz.filter_mono nhdsWithin_le_nhds).mono fun _ ht => (ht.sub hc).div_const _
  obtain ⟨v,hv,hu,hw⟩ := h.exchange he hg
  refine ⟨-(v/z 0),?_,to_log (Y:=fun _ => z) hp punctured tendsto_const_nhds hu,
    to_log (Y:=fun p : ℝ × ℝ => Z p.1) hp (punctured.comp tendsto_snd)
      (hc.comp tendsto_fst) hw⟩
  apply (hv.div hc hp.ne').neg.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  have hh := h₀.self_of_nhds β hb
  change -(-L β*Z β 0/Z β 0) = L β
  rw [mul_div_cancel_right₀ _ hh.ne',neg_neg]

end ChargeLimit.ThermalJet
