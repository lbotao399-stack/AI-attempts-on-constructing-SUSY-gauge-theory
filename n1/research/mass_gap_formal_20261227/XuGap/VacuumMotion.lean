import XuGap.VacuumFixed

/-!
# The momentum action and the corresponding local projections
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

theorem split_jointVector (p : FourMomentum) : splitPosition (jointVector p) = p := by
  apply Prod.ext
  · rfl
  ext i
  rfl

theorem jointVector_split (k : Momentum) : jointVector (splitPosition k) = k := by
  ext i
  cases i using Fin.cases <;> rfl

variable (A : LorentzAction S L)

omit [CompleteSpace H] in
theorem LorentzAction.inverse_momentum (g : L) (p : FourMomentum) :
    A.momentum g⁻¹ (A.momentum g p) = p := by
  rw [← A.productMomentum,inv_mul_cancel,A.unitMomentum]

def LorentzAction.four (g : L) : Momentum ≃ᵐ Momentum where
  toFun k := jointVector (A.momentum g (splitPosition k))
  invFun k := jointVector (A.momentum g⁻¹ (splitPosition k))
  left_inv k := by
    dsimp only
    rw [split_jointVector,A.inverse_momentum,jointVector_split]
  right_inv k := by
    dsimp only
    rw [split_jointVector,← A.productMomentum,mul_inv_cancel,A.unitMomentum,jointVector_split]
  measurable_toFun := (jointVector.continuous.comp ((A.motion g).continuous.comp
    splitPosition_continuous)).measurable
  measurable_invFun := (jointVector.continuous.comp ((A.motion g⁻¹).continuous.comp
    splitPosition_continuous)).measurable

omit [CompleteSpace H] in
theorem LorentzAction.four_joint (g : L) (p : FourMomentum) :
    A.four g (jointVector p) = jointVector (A.momentum g p) := by
  change jointVector (A.momentum g (splitPosition (jointVector p))) = _
  rw [split_jointVector]

omit [CompleteSpace H] in
theorem LorentzAction.four_mul (g l : L) (k : Momentum) :
    A.four (g*l) k = A.four g (A.four l k) := by
  change jointVector (A.momentum (g*l) (splitPosition k)) =
    A.four g (jointVector (A.momentum l (splitPosition k)))
  rw [A.four_joint,A.productMomentum]

omit [CompleteSpace H] in
theorem LorentzAction.four_select (g : L) {s : Set Momentum}
    (hs : MeasurableSet s) (x : H) :
    S.select s ((A.motion g).W x) =
      (A.motion g).W (S.select (A.four g ⁻¹' s) x) := by
  have eq : spectralEvent (jointVector ⁻¹' s) ∘ A.momentum g =
      spectralEvent (jointVector ⁻¹' (A.four g ⁻¹' s)) := by
    funext p
    by_cases h : jointVector (A.momentum g p) ∈ s <;>
      simp [spectralEvent,indicator,A.four_joint,h]
  rw [JointSpectrum.select,(A.motion g).implement _
    (spectralEvent_bounded (hs.preimage jointVector.continuous.measurable)),eq]
  rfl

omit [CompleteSpace H] in
theorem JointSpectrum.select_in (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) (hb : s ⊆ belowEnergy E) (x : H) :
    S.cut E (S.select s x) = S.select s x := by
  have e := S.select_commute hs (energySymbol_bounded E) x
  change S.select s (S.cut E x) = S.cut E (S.select s x) at e
  rw [← e,← ContinuousLinearMap.mul_apply,S.select_below hs hb]

omit [CompleteSpace H] in
theorem JointSpectrum.select_hermitian (S : JointSpectrum H) {s : Set Momentum}
    (hs : MeasurableSet s) (x y : H) :
    ⟪S.select s x,y⟫_ℂ = ⟪x,S.select s y⟫_ℂ := by
  let f := spectralEvent (jointVector ⁻¹' s)
  have h : (fun p => star (f p)) = f := by
    funext p
    by_cases hp : jointVector p ∈ s <;> simp [f,spectralEvent,hp]
  exact (S.starLaw (f := f) (spectralEvent_bounded
    (hs.preimage jointVector.continuous.measurable)) x y).trans (by rw [h]; rfl)

#print axioms XuGap.split_jointVector
#print axioms XuGap.jointVector_split
#print axioms XuGap.LorentzAction.inverse_momentum
#print axioms XuGap.LorentzAction.four_joint
#print axioms XuGap.LorentzAction.four_mul
#print axioms XuGap.LorentzAction.four_select
#print axioms XuGap.JointSpectrum.select_in
#print axioms XuGap.JointSpectrum.select_hermitian

end XuGap
