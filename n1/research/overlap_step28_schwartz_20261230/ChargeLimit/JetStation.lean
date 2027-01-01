import ChargeLimit.JetFlat

/-! Every fixed time derivative is still stationary along the same zero section. -/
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

lemma Flat.congr (hf : Flat f) {g : ℝ × X → ℝ} (he : g =ᶠ[𝓝 0] f) : Flat g := by
  have h0 : Tendsto (fun s : ℝ => (s,(0:X))) (𝓝 0) (𝓝 0) := (curve 0).continuousAt
  filter_upwards [hf,h0.eventually he.eventually_nhds] with t ht hh
  have hg : g =ᶠ[𝓝 (t,0)] f := hh
  rw [hg.self_of_nhds,hg.fderiv_eq]
  exact ht

lemma Flat.iterate (hf : Flat f) (h : ContDiffAt ℝ ∞ f 0) (n : ℕ) : Flat (jet f n) := by
  induction n with
  | zero => rwa [jet_zero]
  | succ n ih =>
    have hs := jet_smooth h n
    have h2 : ContDiffAt ℝ 2 (jet f n) 0 :=
      hs.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
    apply (ih.next h2).congr
    filter_upwards [h2.eventually (by norm_num)] with q hq
    exact successor (hq.differentiableAt (by norm_num))

lemma station (hf : ContDiffAt ℝ ∞ f 0)
    (h0 : ∀ᶠ t : ℝ in 𝓝 0, f (t,0) = 0) (hp : ∀ᶠ p : ℝ × X in 𝓝 0, 0 ≤ f p) :
    Flat f := by
  have hd : ContDiffAt ℝ 1 f 0 := hf.of_le (by simp)
  have h : Tendsto (fun s : ℝ => (s,(0:X))) (𝓝 0) (𝓝 0) := (curve 0).continuousAt
  filter_upwards [h0,h.eventually hp.eventually_nhds,h.eventually (hd.eventually (by norm_num))]
    with t ht hh he
  have hm : IsLocalMin f (t,0) := hh.mono fun _ h' => ht.trans_le h'
  exact ⟨ht,hm.hasFDerivAt_eq_zero (he.differentiableAt one_ne_zero).hasFDerivAt⟩

end ChargeLimit.ThermalJet
