import XuGap.ActualD01FixedBorelMask
import XuGap.ActualD01HistorySourceMeasurable
namespace XuGap.ActualD01HistoryMaskMeasurable
noncomputable section
open scoped Matrix ComplexOrder Matrix.L2OpNorm Topology BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01HistoryWindow ActualD01CollarEnergyExtension
open ActualD01HistorySourceMeasurable ActualD01FixedBorelMask ActualD01JointBorelMask
open ActualD01PhysicalWindowSplit ActualD01SpectralProjection ActualD01PhysicalRowNorm ActualD01HistoryHighBound
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω]
variable (h:HaarHistory r (Ω:=Ω))
def extensionHighRows (q:ℝ) (hq:0<q) (f g:Ω → r.slots → ℂ) (ω:Ω):Fin 2 → r.slots → ℂ :=
  ![f ω ᵥ* fixedHigh ⟨q^2,sq_pos_of_pos hq⟩ (h.links ω),g ω]
def extensionLowRows (q:ℝ) (hq:0<q) (f g:Ω → r.slots → ℂ) (ω:Ω):Fin 2 → r.slots → ℂ :=
  ![f ω ᵥ* fixedLow ⟨q^2,sq_pos_of_pos hq⟩ (h.links ω),g ω]
theorem extension_high_rows_measurable (q:ℝ) (hq:0<q) (f g:Ω → r.slots → ℂ)
    (hf:Measurable f) (hg:Measurable g):Measurable (extensionHighRows r h q hq f g) := by
  have hE:Measurable (fun ω=>fixedHigh ⟨q^2,sq_pos_of_pos hq⟩ (h.links ω)) :=
    (fixed_high_measurable (n:=r.geometry.n) ⟨q^2,sq_pos_of_pos hq⟩).comp h.measurable_links
  apply measurable_pi_lambda
  intro j
  fin_cases j
  · exact measurable_vecmul r f (fun ω=>_) hf hE
  · exact hg
theorem extension_low_rows_measurable (q:ℝ) (hq:0<q) (f g:Ω → r.slots → ℂ)
    (hf:Measurable f) (hg:Measurable g):Measurable (extensionLowRows r h q hq f g) := by
  have hE:Measurable (fun ω=>fixedLow ⟨q^2,sq_pos_of_pos hq⟩ (h.links ω)) :=
    (fixed_low_measurable (n:=r.geometry.n) ⟨q^2,sq_pos_of_pos hq⟩).comp h.measurable_links
  apply measurable_pi_lambda
  intro j
  fin_cases j
  · exact measurable_vecmul r f (fun ω=>_) hf hE
  · exact hg
/-- No measurable eigenbasis, no change to original stage or normalized history. -/
theorem original_history_high_density_measurable (q:ℝ) (hq:0<q)
    (f g:Ω → r.slots → ℂ) (hf:Measurable f) (hg:Measurable g):
    Measurable (historyDensity r h 2 (highRows r h q f g)) := by
  rw [history_density_support_eq r h 2 _ (extensionHighRows r h q hq f g)]
  · exact history_density_measurable r h _ _ (extension_high_rows_measurable r h q hq f g hf hg)
  · intro ω ha
    unfold highRows extensionHighRows highProjection
    rw [fixed_high_eq,extension_mask_eq_support r.beta (h.links ω) ha]
theorem original_history_low_density_measurable (q:ℝ) (hq:0<q)
    (f g:Ω → r.slots → ℂ) (hf:Measurable f) (hg:Measurable g):
    Measurable (historyDensity r h 2 (lowRows r h q f g)) := by
  rw [history_density_support_eq r h 2 _ (extensionLowRows r h q hq f g)]
  · exact history_density_measurable r h _ _ (extension_low_rows_measurable r h q hq f g hf hg)
  · intro ω ha
    unfold lowRows extensionLowRows lowProjection
    rw [fixed_low_eq,extension_mask_eq_support r.beta (h.links ω) ha]
/-- The physical comparison theorem no longer assumes measurability of the chosen
spectral frame or the high density separately; literal measurable source rows suffice. -/
theorem original_history_high_comparison_borel (a b c d:ℝ) (ha:0<a) (hb:0<b) (hc:0≤c) (hd:0≤d)
    (f g:Ω → r.slots → ℂ) (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (hfm:Measurable f) (hgm:Measurable g)
    (hF:∀ ω,‖rowEuc (f ω)‖≤Real.sqrt a*c)
    (hG:∀ ω,‖rowEuc (g ω)‖≤Real.sqrt a*d):
    (∫ ω,‖historyDensity r h 2 (highRows r h (a*b) f g) ω‖ ∂h.law)≤c*d/b :=
  actual_history_high_comparison r h a b c d ha hb hc hd f g hf hg hF hG
    (original_history_high_density_measurable r h _ (mul_pos ha hb) f g hfm hgm).aestronglyMeasurable
#print axioms extension_high_rows_measurable
#print axioms extension_low_rows_measurable
#print axioms original_history_high_density_measurable
#print axioms original_history_low_density_measurable
#print axioms original_history_high_comparison_borel
end
end XuGap.ActualD01HistoryMaskMeasurable
