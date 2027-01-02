import TargetLocalNoise.Charge

/-! The sample has one physical gauge field. No derivative of the price or of the integrating measure appears. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}
variable {A : Ω → E → Frame N} {Q : Ω → E → ℂ} {B K : Ω → ℝ}
def readout (ρ : Chart N) (f : GaugeField N → ℂ) (A : Ω → E → Frame N)
    (Q : Ω → E → ℂ) (w : Ω) (z : E) := Q w z * readField ρ f (A w z)

structure LocalLaw (ρ : Chart N) (P : Set (Edge N)) (f : GaugeField N → ℂ)
    (T : E →L[ℝ] Frame N) (r s a : ℝ) : Prop where
  law : PatchLaw ρ P f
  lift : Lifted P
  vanishes : f 1 = 0
  osc : Oscillation P T s
  nonneg : 0 ≤ s
  radius : 0 ≤ r
  small : r ≤ 1
  noise : 0 ≤ a
  unit : a ≤ 1

structure Realization (ρ : Chart N) (f : GaugeField N → ℂ)
    (T : E →L[ℝ] Frame N) (M r a : ℝ) (A : Ω → E → Frame N)
    (Q : Ω → E → ℂ) (B K : Ω → ℝ) (w : Ω) : Prop where
  sample : Sample (readField ρ f) (A w) M r (a*K w)
  first : ‖fderiv ℝ (A w) 0 - T‖ ≤ a * K w
  weight : Density (Q w) (B w) (a*K w)
  factor : 0 ≤ B w
  size : 0 ≤ K w

omit [MeasurableSpace Ω] in
theorem Realization.smooth {w : Ω} (p : Realization ρ f T M r a A Q B K w)
    (z : E) (hz : ‖z‖ ≤ 1) : ContDiffAt ℝ 6 (readout ρ f A Q w) z :=
  (p.weight z hz).1.mul (p.sample.smooth z hz)

omit [MeasurableSpace Ω] in
theorem pointwise (h : LocalLaw ρ P f T r s a)
    {w : Ω} (p : Realization ρ f T M r a A Q B K w)
    {k : ℕ} (hk : k ≤ 6) (z : E) (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (readout ρ f A Q w) z‖ ≤ charge M r s a B K w := by
  have hf := p.sample.radial _ (left_mem_segment ℝ 0 _)
  have hm := (norm_nonneg _).trans (hf.2 0 (by decide))
  have h0 : readField ρ f 0 = 0 := by simpa only [readField,ρ.at_zero] using h.vanishes
  have h1 := first_zero h.law (hf.1.differentiableAt (by norm_num))
  have h2 := slope h.law h.lift hf h.nonneg h.osc p.first
  exact (density_bound p.sample h.radius h.small p.weight p.factor h0 h1 h2 hk z hz).trans
    (cap hm h.radius h.noise h.unit p.factor p.size hk)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.readout
#print axioms TargetLocalNoise.LocalLaw
#print axioms TargetLocalNoise.Realization
#print axioms TargetLocalNoise.Realization.smooth
#print axioms TargetLocalNoise.pointwise
