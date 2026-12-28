import XuGap.VacuumControl
import XuGap.VacuumZoom

/-!
# The derivative on an arbitrary bounded spectral event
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
theorem JointSpectrum.select_commute (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) {f : FourMomentum → ℂ} (hf : BoundedSymbol f) (x : H) :
    S.select s (S.read f x) = S.read f (S.select s x) := by
  have h := spectralEvent_bounded (hs.preimage jointVector.continuous.measurable)
  rw [JointSpectrum.select,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    ← S.mul h hf,← S.mul hf h]
  simp only [mul_comm]

omit [CompleteSpace H] in
theorem JointSpectrum.pair_vacuum (S : JointSpectrum H) {Ω : H} (h : S.cut 0 Ω = Ω)
    (he : 0 ≤ E) (u z : WeylPair) : S.read (pairMultiplier E u z) Ω = 0 := by
  have b : BoundedSymbol (fun _ => 0) :=
    ⟨measurable_const,0,fun _ => norm_zero.le⟩
  rw [← h,JointSpectrum.cut,← ContinuousLinearMap.mul_apply,
    ← S.mul (pairMultiplier_symbol E u z) (energySymbol_bounded _)]
  have eq : S.read (fun p => pairMultiplier E u z p * energySymbol 0 p) = S.read (fun _ => 0) := by
    apply S.congr ((pairMultiplier_symbol E u z).product (energySymbol_bounded _)) b
    intro p hp
    by_cases h0 : p.1 ≤ 0
    · have hx : p = 0 := Prod.ext (le_antisymm h0 ((norm_nonneg _).trans hp))
        (norm_le_zero_iff.mp (hp.trans h0))
      rw [pairMultiplier_on E u z p hp (h0.trans he),hx,map_zero]
      simp [momentumPair_apply,spinSymbol]
    simp [energySymbol,h0]
  rw [eq,S.zero,ContinuousLinearMap.zero_apply]

theorem MultipletLabels.vector_derivative (he : 0 ≤ E) (u z : WeylPair) (v : V) :
    a.vector E (F.rightHook.direction v u z) =
      Complex.I • S.read (pairMultiplier E u z) (a.vector E v) := by
  change a.read _ E X.fields.vacuum = Complex.I • S.read _ (a.read v E X.fields.vacuum)
  rw [a.pair_derivative he,← S.pair_read,translationAction,LinearMap.smul_apply,
    gradedAction_even,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,S.pair_vacuum X.ground he,
    map_zero,sub_zero]

theorem MultipletLabels.control_derivative {μ : Measure Momentum} {v : V}
    (h : v ∈ a.controlled μ) (u z : WeylPair) :
    F.rightHook.direction v u z ∈ a.controlled μ := by
  intro E he s hs hz
  rw [a.vector_derivative he,map_smul,S.select_commute hs (pairMultiplier_symbol E u z),
    h E he s hs hz,map_zero,smul_zero]

theorem MultipletLabels.zoom_derivative (μ : Measure Momentum) (k : Momentum) (r : ℝ)
    (u z : WeylPair) (v : V) :
    a.zoom μ k r (F.rightHook.direction v u z) =
      Complex.I • S.read (pairMultiplier (‖k‖+1) u z) (a.zoom μ k r v) := by
  simp only [MultipletLabels.zoom,LinearMap.smul_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,a.vector_derivative (by positivity : 0 ≤ ‖k‖ + 1),map_smul,
    S.select_commute measurableSet_closedBall (pairMultiplier_symbol _ u z)]
  rw [smul_comm]

#print axioms XuGap.JointSpectrum.select_commute
#print axioms XuGap.JointSpectrum.pair_vacuum
#print axioms XuGap.MultipletLabels.vector_derivative
#print axioms XuGap.MultipletLabels.control_derivative
#print axioms XuGap.MultipletLabels.zoom_derivative

end XuGap
