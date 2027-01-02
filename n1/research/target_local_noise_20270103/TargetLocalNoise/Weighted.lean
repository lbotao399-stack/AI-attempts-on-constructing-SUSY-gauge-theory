import TargetLocalNoise.Guard

/-! The product, on the actual support including its boundary. The scalar, the density, and the Gaussian envelope live on one sample space. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}
variable {A : Ω → E → Frame N} {Q : Ω → E → ℂ} {B K : Ω → ℝ}
open Metric
variable {V : Ω → ℝ}
structure Data (ρ : Chart N) (f : GaugeField N → ℂ) (T : E →L[ℝ] Frame N)
    (M r a : ℝ) (A : Ω → E → Frame N) (Q : Ω → E → ℂ) (B V K : Ω → ℝ) (w : Ω) :
    Prop where
  positive : 0 ≤ B w ∧ 0 ≤ V w ∧ 0 ≤ K w
  moving : Moving (Q w) (B w) (V w) (a*K w)
  patch : ∀ z, ‖z‖ ≤ 1 → z ∈ closure (Function.support (Q w)) →
    Active (readField ρ f) T (A w) z M r (a*K w)

omit [MeasurableSpace Ω] in
theorem weighted_sample (h : LocalLaw ρ P f T r s a) (ht : ‖T‖ ≤ r)
    (hm : 0 ≤ M) {w : Ω} (hp : Data ρ f T M r a A Q B V K w) (z : E) (hz : ‖z‖ ≤ 1) :
    ContDiffAt ℝ 6 (readout ρ f A Q w) z ∧
    ∀ k : ℕ, k ≤ 6 →
      ‖iteratedFDeriv ℝ k (readout ρ f A Q w) z‖ ≤
        charge (4*M) r s a (total a B V K) K w := by
  obtain ⟨hb,hv,hk⟩ := hp.positive
  have hd := mul_nonneg h.noise hk
  have hh : 0 ≤ total a B V K w := (cost_variation hb hv hk h.noise).1
  have hg := guarded h ht hm hh hd (hp.moving.density hv hd) z hz (hp.patch z hz)
  exact ⟨hg.1,fun _ hi => (hg.2 _ hi).trans
    (cap (by positivity) h.radius h.noise h.unit hh hk hi)⟩

variable [FiniteDimensional ℝ E]
theorem control (h : LocalLaw ρ P f T r s a) (ht : ‖T‖ ≤ r) (hm : 0 ≤ M)
    (hp : ∀ᵐ w ∂μ, Data ρ f T M r a A Q B V K w)
    (hI : Integrable (charge (4*M) r s a (total a B V K) K) μ)
    {S : Set E} (hs : ball 0 1 ⊆ closure S)
    (hc : ∀ x ∈ S, AEStronglyMeasurable (fun w => readout ρ f A Q w x) μ) :
    ClosedControl μ (ball 0 1) (readout ρ f A Q) (charge (4*M) r s a (total a B V K) K) := by
  have he : ∀ᵐ w ∂μ, ∀ x ∈ closure (ball (0:E) 1), ContDiffAt ℝ 6 (readout ρ f A Q w) x :=
    hp.mono fun _ hw x hx => (weighted_sample h ht hm hw x (unit_mem.mp hx)).1
  have hn : ∀ᵐ w ∂μ, ∀ k : ℕ, k ≤ 6 → ∀ x ∈ closure (ball (0:E) 1),
      ‖iteratedFDeriv ℝ k (readout ρ f A Q w) x‖ ≤
        charge (4*M) r s a (total a B V K) K w :=
    hp.mono fun _ hw _ hk x hx => (weighted_sample h ht hm hw x (unit_mem.mp hx)).2 _ hk
  refine ⟨dominated_of_values isOpen_ball hI ?_ ?_ ?_,convex_ball _ _,he,hn⟩
  · intro x hx
    exact extend_measurable (F:=readout ρ f A Q) hc (hs hx)
      (he.mono fun _ hw => (hw x (subset_closure hx)).continuousAt)
  · exact he.mono fun _ hw x hx => hw x (subset_closure hx)
  · exact hn.mono fun _ hw k hk x hx => hw k hk x (subset_closure hx)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Data
#print axioms TargetLocalNoise.weighted_sample
#print axioms TargetLocalNoise.control
