import ChargeLimit.JetLinearZero

/-! Completeness applied to secants approximating the thermal coefficients. -/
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

lemma approach (h : ∀ ε : ℝ, 0 < ε → ∃ w : ℝ, ∀ᶠ β : ℝ in atTop, dist (L β) w < ε) :
    ∃ v, Tendsto L atTop (𝓝 v) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨w,hw⟩ := h _ (half_pos he)
  let S := {β | dist (L β) w < ε/2}
  refine ⟨L '' S,image_mem_map (show S ∈ atTop from hw),?_⟩
  rintro _ ⟨β,hβ,rfl⟩ _ ⟨γ,hγ,rfl⟩
  exact (dist_triangle_right _ _ w).trans_lt ((add_lt_add hβ hγ).trans_eq (add_halves _))

lemma punctured : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma comparison (hr : 0 < r)
    (he : ∀ᶠ β : ℝ in atTop,
      ∀ t : ℝ, t ≠ 0 → |t| < r → |quotient (Z β) t - L β| ≤ M * |t|)
    (hg : ∀ᶠ t : ℝ in 𝓝[≠] 0, Tendsto (fun β => quotient (Z β) t) atTop (𝓝 (g t))) :
    ∃ v, Tendsto L atTop (𝓝 v) := by
  apply approach
  intro ε hε
  have ht := punctured.abs.const_mul M
  rw [abs_zero,mul_zero] at ht
  obtain ⟨t,⟨hn,hs⟩,hv,hh⟩ := ((small hr).and
    (hg.and (ht.eventually (gt_mem_nhds (half_pos hε))))).exists
  refine ⟨g t,?_⟩
  filter_upwards [he,Metric.tendsto_nhds.mp hv _ (half_pos hε)] with β hb hu
  have hd : dist (L β) (quotient (Z β) t) < ε/2 := by
    rw [dist_comm,Real.dist_eq]
    exact (hb _ hn hs).trans_lt hh
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd hu).trans_eq (add_halves _))

end ChargeLimit.ThermalJet
