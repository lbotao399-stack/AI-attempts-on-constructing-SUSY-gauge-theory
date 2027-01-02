import TargetLocalNoise.Budget

/-! Gaussian controls on the same field as the integrand. The sharp base price can be supplied directly. Neither independence nor a bound on the number of possible guard predicates is used. -/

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
variable {I : Type*} [Fintype I] [Nonempty I] {G : I → Ω → ℝ}
variable {p q : ℕ} {m v R D : ℝ} [IsProbabilityMeasure μ]
variable [FiniteDimensional ℝ E] {C L b : ℝ}
theorem gaussian_bound (h : LocalLaw ρ P f T (C/L) (C/L^2) a)
    (hl : 1 ≤ L) (hc : 0 ≤ C) (hc' : C ≤ L) (ht : ‖T‖ ≤ C/L) (hm : 0 ≤ M)
    (hp : ∀ᵐ w ∂μ, Data ρ f T M (C/L) a A Q B V K w)
    (hb : Integrable B μ) (hv : AEMeasurable V μ) (hk : AEMeasurable K μ)
    (eb : (∫ w, B w ∂μ) ≤ b)
    (g : Marginals μ G m v) (hm' : 0 ≤ m) (hv' : 0 ≤ v)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hg : ∀ᵐ w ∂μ, Growth G p q R D B V K w)
    {S : Set E} (hs : ball 0 1 ⊆ closure S)
    (he : ∀ x ∈ S, AEStronglyMeasurable (fun w => readout ρ f A Q w x) μ) :
    Six μ ρ f A Q (priceAt C L (4*M) b (noiseCost (Fintype.card I) p q m v R D) a) := by
  obtain ⟨hj,ej⟩ := joint_price g hm' hv' hr hd hb.aemeasurable hv hk
    (hp.mono fun _ hw => hw.positive) hg
  exact measured_bound h hl hc hc' ht hm hp hb hv hk hj eb ej hs he

theorem gaussian_full (h : LocalLaw ρ P f T (C/L) (C/L^2) a)
    (hl : 1 ≤ L) (hc : 0 ≤ C) (hc' : C ≤ L) (ht : ‖T‖ ≤ C/L) (hm : 0 ≤ M)
    (hp : ∀ᵐ w ∂μ, Data ρ f T M (C/L) a A Q B V K w)
    (hb : AEMeasurable B μ) (hv : AEMeasurable V μ) (hk : AEMeasurable K μ)
    (g : Marginals μ G m v) (hm' : 0 ≤ m) (hv' : 0 ≤ v)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hg : ∀ᵐ w ∂μ, Growth G p q R D B V K w)
    {S : Set E} (hs : ball 0 1 ⊆ closure S)
    (he : ∀ x ∈ S, AEStronglyMeasurable (fun w => readout ρ f A Q w x) μ) :
    Six μ ρ f A Q (priceAt C L (4*M) (R * costMoment (Fintype.card I) p m v)
      (noiseCost (Fintype.card I) p q m v R D) a) := by
  obtain ⟨hi,ei⟩ := base_price g hm' hv' hr hb
    (hp.mono fun _ hw => ⟨hw.positive.1,hw.positive.2.1⟩) hg
  exact gaussian_bound h hl hc hc' ht hm hp hi hv hk ei g hm' hv' hr hd hg hs he

end
end TargetLocalNoise

#print axioms TargetLocalNoise.gaussian_bound
#print axioms TargetLocalNoise.gaussian_full
