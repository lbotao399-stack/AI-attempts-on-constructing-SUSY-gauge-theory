import XuGap.ActualD01OriginalMaskedLinearity
namespace XuGap.ActualD01HistoryHighTelescope
noncomputable section
open scoped Matrix
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01HistoryWindow ActualD01HistoryHighBound
open ActualD01PhysicalWindowSplit ActualD01PhysicalRowNorm ActualD01OriginalMaskedLinearity
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω] (h:HaarHistory r (Ω:=Ω))
def highDensity (q:ℝ) (f g:Ω → r.slots → ℂ):Ω → ℂ :=
  historyDensity r h 2 (highRows r h q f g)
theorem high_density_telescope (q:ℝ)
    (B₁ B₂ T₁ T₂:Ω → r.slots → ℂ) (ω:Ω):
    highDensity r h q B₁ B₂ ω=
      highDensity r h q T₁ T₂ ω+
      highDensity r h q (fun ω=>B₁ ω-T₁ ω) B₂ ω+
      highDensity r h q T₁ (fun ω=>B₂ ω-T₂ ω) ω :=
  masked_density_telescope r h (fun ω=>highProjection (h.links ω) q) B₁ B₂ T₁ T₂ ω
/-- Same actual source and history comparison bound. The F-source integrals are the
required actual quantitative Probe/Measured supplier, not supplied by this lemma.
There is no separate inverse law, history refit, or replacement of the physical rows. -/
theorem original_high_comparison_telescope
    (a b c d e₁ e₂:ℝ) (ha:0<a) (hb:0<b) (hc:0≤c) (hd:0≤d)
    (B₁ B₂ T₁ T₂:Ω → r.slots → ℂ)
    (ht₁:∀ ω,T₁ ω ᵥ* chir=T₁ ω) (ht₂:∀ ω,T₂ ω ᵥ* chir= -T₂ ω)
    (hT₁:∀ ω,‖rowEuc (T₁ ω)‖≤Real.sqrt a*c)
    (hT₂:∀ ω,‖rowEuc (T₂ ω)‖≤Real.sqrt a*d)
    (hmB:AEStronglyMeasurable (highDensity r h (a*b) B₁ B₂) h.law)
    (hmT:AEStronglyMeasurable (highDensity r h (a*b) T₁ T₂) h.law)
    (hiT:Integrable (fun ω=>‖highDensity r h (a*b) T₁ T₂ ω‖) h.law)
    (hi₁:Integrable (fun ω=>‖highDensity r h (a*b) (fun x=>B₁ x-T₁ x) B₂ ω‖) h.law)
    (hi₂:Integrable (fun ω=>‖highDensity r h (a*b) T₁ (fun x=>B₂ x-T₂ x) ω‖) h.law)
    (he₁:(∫ ω,‖highDensity r h (a*b) (fun x=>B₁ x-T₁ x) B₂ ω‖ ∂h.law)≤e₁)
    (he₂:(∫ ω,‖highDensity r h (a*b) T₁ (fun x=>B₂ x-T₂ x) ω‖ ∂h.law)≤e₂):
    (∫ ω,‖highDensity r h (a*b) B₁ B₂ ω‖ ∂h.law)≤c*d/b+e₁+e₂ := by
  let t:=fun ω=>‖highDensity r h (a*b) T₁ T₂ ω‖
  let u:=fun ω=>‖highDensity r h (a*b) (fun x=>B₁ x-T₁ x) B₂ ω‖
  let v:=fun ω=>‖highDensity r h (a*b) T₁ (fun x=>B₂ x-T₂ x) ω‖
  have hit:Integrable t h.law:=hiT
  have hiu:Integrable u h.law:=hi₁
  have hiv:Integrable v h.law:=hi₂
  have hsum:Integrable (fun ω=>t ω+u ω+v ω) h.law:=(hit.add hiu).add hiv
  have hle:∀ ω,‖highDensity r h (a*b) B₁ B₂ ω‖≤t ω+u ω+v ω:=by
    intro ω
    rw [high_density_telescope r h (a*b) B₁ B₂ T₁ T₂]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hiB:Integrable (fun ω=>‖highDensity r h (a*b) B₁ B₂ ω‖) h.law:=by
    apply hsum.mono' hmB.norm
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hle ω
  have hc':(∫ ω,t ω ∂h.law)≤c*d/b:=
    actual_history_high_comparison r h a b c d ha hb hc hd T₁ T₂ ht₁ ht₂ hT₁ hT₂ hmT
  calc
    _≤∫ ω,t ω+u ω+v ω ∂h.law:=integral_mono hiB hsum hle
    _=(∫ ω,(t+u) ω ∂h.law)+(∫ ω,v ω ∂h.law):=
      integral_add (hit.add hiu) hiv
    _=(∫ ω,t ω ∂h.law)+(∫ ω,u ω ∂h.law)+(∫ ω,v ω ∂h.law):=by
      exact congrArg (fun x:ℝ=>x+(∫ ω,v ω ∂h.law)) (integral_add hit hiu)
    _≤_:=add_le_add (add_le_add hc' he₁) he₂
#print axioms high_density_telescope
#print axioms original_high_comparison_telescope
end
end XuGap.ActualD01HistoryHighTelescope
