import XuGap.VacuumDerivative

/-!
# Local multiplier errors on spectral projections with the forward support condition
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

omit [CompleteSpace H] in
theorem JointSpectrum.select_idem (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) (x : H) : S.select s (S.select s x) = S.select s x := by
  have b := spectralEvent_bounded (hs.preimage jointVector.continuous.measurable)
  rw [JointSpectrum.select,← ContinuousLinearMap.mul_apply,← S.mul b b]
  have h : (fun p => spectralEvent (jointVector ⁻¹' s) p *
      spectralEvent (jointVector ⁻¹' s) p) = spectralEvent (jointVector ⁻¹' s) := by
    funext p
    by_cases h : jointVector p ∈ s <;> simp [spectralEvent,h]
  rw [h]

theorem MultipletLabels.zoom_selected (μ : Measure Momentum) (k : Momentum) (r : ℝ) (v : V) :
    S.select (closedBall k r) (a.zoom μ k r v) = a.zoom μ k r v := by
  simp only [MultipletLabels.zoom,LinearMap.smul_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,map_smul,S.select_idem measurableSet_closedBall]

omit [CompleteSpace H] in
theorem JointSpectrum.select_error (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) {x : H} (hx : S.select s x = x)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) {c : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ p, ‖p.2‖ ≤ p.1 → jointVector p ∈ s → ‖f p - c‖ ≤ d) :
    ‖S.read f x - c • x‖ ≤ d * ‖x‖ := by
  have hc : BoundedSymbol (fun _ => c) := ⟨measurable_const,‖c‖,fun _ => le_rfl⟩
  have b := spectralEvent_bounded (hs.preimage jointVector.continuous.measurable)
  have e := S.future_cost ((hf.diff hc).product b) hd (by
    intro p hp
    by_cases hs' : jointVector p ∈ s
    · simpa [spectralEvent,hs'] using h p hp hs'
    simpa [spectralEvent,hs'] using hd)
  rw [S.mul (hf.diff hc) b,S.sub hf hc,S.constant] at e
  change ‖(S.read f - c • 1) * S.select s‖ ≤ d at e
  have g := ContinuousLinearMap.le_of_opNorm_le _ e x
  simpa only [ContinuousLinearMap.mul_apply,hx,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply] using g

#print axioms XuGap.JointSpectrum.select_idem
#print axioms XuGap.MultipletLabels.zoom_selected
#print axioms XuGap.JointSpectrum.select_error

end XuGap
