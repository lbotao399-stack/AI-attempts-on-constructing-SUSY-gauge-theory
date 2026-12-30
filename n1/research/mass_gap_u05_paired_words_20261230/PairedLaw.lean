import PairedWords.ReadDensity

/-! Evaluate the two unmarked ket densities against a finite family of rows on the common history space. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {I X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [MeasurableSpace Ω] {ν : Measure Ω} {p q : Ω → ℝ}
variable {M ε : ℝ}

theorem measurable_read {L : Ω → X →L[ℂ] ℂ} {F : Ω → X} (hL : AEStronglyMeasurable L ν)
    (hF : AEStronglyMeasurable F ν) :
    AEStronglyMeasurable (fun w => L w (F w)) ν := by
  have hc : Continuous (fun p : (X →L[ℂ] ℂ) × X => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable (hL.prodMk hF)

def reading (ν : Measure Ω) (p : Ω → ℝ) (F : Ω → X) (L : Ω → X →L[ℂ] ℂ) : ℂ :=
  historyIntegral ν p (fun w => L w (F w))

theorem DrawPair.compare {F G : Ω → X} {L R : Ω → X →L[ℂ] ℂ}
    (h : DrawPair ν p q (M*ε))
    (hF : AEStronglyMeasurable F ν) (hG : AEStronglyMeasurable G ν)
    (hL : AEStronglyMeasurable L ν) (hR : AEStronglyMeasurable R ν)
    (hk : ∀ᵐ w ∂ν, Within M (M * ε) (F w) (G w))
    (hr : ∀ᵐ w ∂ν, Within M (M * ε) (L w) (R w)) :
    Within (M^2) ((M+2)*M^2*ε) (reading ν p F L) (reading ν q G R) := by
  have hw : ∀ᵐ w ∂ν, Within (M*M) (M*ε*M + M*(M*ε)) (L w (F w)) (R w (G w)) :=
    (hr.and hk).mono fun _ hw => hw.1.apply hw.2
  have hh := h.integrate (measurable_read hL hF) (measurable_read hR hG) (mul_self_nonneg M) hw
  rw [sq]
  exact ⟨h.left.size (hw.mono fun _ b => b.left),h.right.size (hw.mono fun _ b => b.right),
    hh.trans (le_of_eq (by ring))⟩

#print axioms PairedWords.measurable_read
#print axioms PairedWords.reading
#print axioms PairedWords.DrawPair.compare

end PairedWords
end
