import TargetLocalNoise.Weighted

/-! The differentiated density changes the small error only. Both weights refer to the unmodified common measure. -/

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
def Six (μ : Measure Ω) (ρ : Chart N) (f : GaugeField N → ℂ) (A : Ω → E → Frame N)
    (Q : Ω → E → ℂ) (u : ℝ) : Prop :=
  ContDiffOn ℝ 6 (average μ ρ f A Q) (closedBall 0 1) ∧
    ∀ k : ℕ, k ≤ 6 → ∀ x : E, ‖x‖ ≤ 1 →
      Integrable (fun w => iteratedFDeriv ℝ k (readout ρ f A Q w) x) μ ∧
      iteratedFDerivWithin ℝ k (average μ ρ f A Q) (closedBall 0 1) x =
        (∫ w, iteratedFDeriv ℝ k (readout ρ f A Q w) x ∂μ) ∧
      ‖iteratedFDerivWithin ℝ k (average μ ρ f A Q) (closedBall 0 1) x‖ ≤ u

theorem Six.mono {u v : ℝ} (p : Six μ ρ f A Q u) (h : u ≤ v) :
    Six μ ρ f A Q v := by
  refine ⟨p.1, fun k hk x hx => ?_⟩
  obtain ⟨hi,he,hb⟩ := p.2 k hk x hx
  exact ⟨hi,he,hb.trans h⟩

theorem conclusion {u : ℝ} {b : Ω → ℝ}
    (g : ClosedControl μ (ball 0 1) (readout ρ f A Q) b)
    (hc : (∫ w, b w ∂μ) ≤ u) : Six μ ρ f A Q u := by
  unfold Six
  rw [← closure_ball 0 one_ne_zero]
  refine ⟨g.regular_on (unit_unique E),fun k hk x hx => ?_⟩
  have hz := unit_mem.mpr hx
  exact ⟨g.weight.mono' (g.measured hk hz) (g.control.mono fun _ hw => hw k hk x hz),
    g.exchange_on (unit_unique E) hk hz,(g.norm_on (unit_unique E) hk hz).trans hc⟩

variable [FiniteDimensional ℝ E] {C L b j : ℝ}
theorem measured_bound (h : LocalLaw ρ P f T (C/L) (C/L^2) a)
    (hl : 1 ≤ L) (hc : 0 ≤ C) (hc' : C ≤ L) (ht : ‖T‖ ≤ C/L) (hm : 0 ≤ M)
    (hp : ∀ᵐ w ∂μ, Data ρ f T M (C/L) a A Q B V K w)
    (hb : Integrable B μ) (hv : AEMeasurable V μ) (hk : AEMeasurable K μ)
    (hj : Integrable (joint B V K) μ)
    (eb : (∫ w, B w ∂μ) ≤ b) (ej : (∫ w, joint B V K w ∂μ) ≤ j)
    {S : Set E} (hs : ball 0 1 ⊆ closure S)
    (he : ∀ x ∈ S, AEStronglyMeasurable (fun w => readout ρ f A Q w x) μ) :
    Six μ ρ f A Q (priceAt C L (4*M) b j a) := by
  have e := hp.mono fun _ hw => hw.positive
  obtain ⟨hi,hu,ei,eu⟩ := masses h.noise hb hv hk hj e
  have b0 := (integral_nonneg_of_ae (e.mono fun _ hw => hw.1)).trans eb
  have j0 := (integral_nonneg_of_ae (e.mono fun _ hw =>
    mul_nonneg (add_nonneg hw.1 hw.2.1) (loss_pos hw.2.2))).trans ej
  apply conclusion (control h ht hm hp (payable _ _ _ _ hi hu) hs he)
  rw [price _ _ _ _ hi hu]
  exact scale hl hc hc' (by positivity) h.noise b0 j0
    (ei.trans (add_le_add eb (mul_le_mul_of_nonneg_left ej h.noise))) (eu.trans ej)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Six
#print axioms TargetLocalNoise.Six.mono
#print axioms TargetLocalNoise.conclusion
#print axioms TargetLocalNoise.measured_bound
