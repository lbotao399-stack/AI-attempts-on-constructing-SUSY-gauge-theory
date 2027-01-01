import ChargeLimit.JetSecant
import ChargeLimit.JetCauchy

/-! Exchange the two limits, including simultaneous unrestricted cooling and small field. -/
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

lemma transfer {ι : Type} {l : Filter ι} {f g u : ι → ℝ}
    (hf : Tendsto f l (𝓝 v)) (hu : Tendsto u l (𝓝 0))
    (h : ∀ᶠ i in l, |g i - f i| ≤ M * |u i|) : Tendsto g l (𝓝 v) := by
  have he := hu.abs.const_mul M
  rw [abs_zero,mul_zero] at he
  have ht : Tendsto (fun i => g i - f i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (h.mono fun i hi => (Real.norm_eq_abs _).trans_le hi) he
  simpa only [sub_add_cancel,zero_add] using ht.add hf

theorem Expansion.exchange (h : Expansion Z)
    (hl : ∀ᶠ β : ℝ in atTop, Tendsto (quotient (Z β)) (𝓝[≠] 0) (𝓝 (L β)))
    (hg : ∀ᶠ t : ℝ in 𝓝[≠] 0, Tendsto (fun β => quotient (Z β) t) atTop (𝓝 (g t))) :
    ∃ v : ℝ, Tendsto L atTop (𝓝 v) ∧ Tendsto g (𝓝[≠] 0) (𝓝 v) ∧
      Tendsto (fun p => quotient (Z p.1) p.2) Thermal.punctured (𝓝 v) := by
  obtain ⟨M,r,_,hr,he⟩ := h.modulus hl
  obtain ⟨v,hv⟩ := comparison hr he hg
  refine ⟨v,hv,transfer (M:=M) (f:=fun _ => v) tendsto_const_nhds punctured ?_,
    transfer (M:=M) (hv.comp tendsto_fst) (punctured.comp tendsto_snd) ?_⟩
  · filter_upwards [small hr,hg] with t ht hu
    exact le_of_tendsto (hu.sub hv).abs (he.mono fun _ h => h t ht.1 ht.2)
  filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually (small hr)] with p hp ht
  exact hp p.2 ht.1 ht.2

end ChargeLimit.ThermalJet
