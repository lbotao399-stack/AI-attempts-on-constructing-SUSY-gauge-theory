import ChargeLimit.GaugeRateLimit

/-! Take the integrated coarse density at fixed field first, then a general physical small-field derivative. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {a b : ℝ}

theorem cold_limit (hc : IsCutoff c) (N : ℕ+) :
    ∀ᶠ V : GaugeField N in 𝓝 1, (∀ β : ℝ, 0 < TreeHaar.density β c V) ∧
      Tendsto (fun β => rate β c V) atTop (𝓝 (Optimum.minimum V)) := by
  filter_upwards [near_one hc N] with V hv
  refine ⟨fun β => (available_iff hc β _).mp hv.1,?_⟩
  have ht := rate_limit hc hv.1
  rwa [hv.2,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at ht

variable {P : ℝ → GaugeField N} {A : Tree.Links N}

lemma tendsto_cold (h : Tree.Tangent P A) : Tendsto P (𝓝 0) (𝓝 1) := by
  rw [← h.cold]
  apply tendsto_pi_nhds.mpr
  rintro ⟨x,i⟩
  exact tendsto_subtype_rng.mpr (h x i).matrix.continuousAt

theorem inner (hc : IsCutoff c) (h : Tree.Tangent P A) :
    ∀ᶠ t in 𝓝[≠] 0, (∀ β : ℝ, 0 < TreeHaar.density β c (P t)) ∧
      Tendsto (fun β => rate β c (P t) / t^2) atTop (𝓝 (Optimum.minimum (P t) / t^2)) := by
  filter_upwards [((tendsto_cold h).mono_left nhdsWithin_le_nhds).eventually (cold_limit hc N)]
    with t ht
  exact ⟨ht.1,ht.2.div_const _⟩

theorem ordered (hc : IsCutoff c) (h : Tree.Tangent P A) :
    Tendsto (fun t => limUnder atTop (fun β => rate β c (P t) / t^2))
      (𝓝[≠] 0) (𝓝 (Tree.effective A / 4)) := by
  apply (Optimum.minimum_limit h).congr'
  filter_upwards [inner hc h] with t ht
  exact ht.2.limUnder_eq.symm

end ChargeLimit.Laplace
