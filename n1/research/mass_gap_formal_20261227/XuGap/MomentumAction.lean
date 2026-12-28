import XuGap.MeasureExhaustion

/-!
# The physical group acts on all four lower momentum coordinates

The inverse action can raise the energy of the external test vector.
A fixed finite enlargement of its band suffices for each group element.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (A : LorentzAction J Λ)

def LorentzAction.onMomenta (g : Λ) : Momentum ≃ᵐ Momentum where
  toFun k := jointVector (A.momentum g (splitPosition k))
  invFun k := jointVector (A.momentum g⁻¹ (splitPosition k))
  left_inv k := by
    dsimp only
    rw [split_joint,← A.productMomentum,inv_mul_cancel,A.unitMomentum,joint_split]
  right_inv k := by
    dsimp only
    rw [split_joint,← A.productMomentum,mul_inv_cancel,A.unitMomentum,joint_split]
  measurable_toFun := (jointVector.continuous.comp
    ((A.motion g).continuous.comp splitPosition_continuous)).measurable
  measurable_invFun := (jointVector.continuous.comp
    ((A.motion g⁻¹).continuous.comp splitPosition_continuous)).measurable

theorem LorentzAction.onMomenta_mul (g h : Λ) (k : Momentum) :
    A.onMomenta (g*h) k = A.onMomenta g (A.onMomenta h k) := by
  change jointVector (A.momentum (g*h) (splitPosition k)) =
    jointVector (A.momentum g (splitPosition (jointVector (A.momentum h (splitPosition k)))))
  rw [split_joint,A.productMomentum]

theorem LorentzAction.vector_push (g : Λ) (v : H) :
    J.vectorMeasure ((A.motion g).W v) = (J.vectorMeasure v).map (A.onMomenta g) := by
  ext t ht
  rw [Measure.map_apply (A.onMomenta g).measurable ht,JointSpectrum.vectorMeasure,
    JointSpectrum.vectorMeasure,Measure.map_apply jointVector.continuous.measurable ht,
    (A.motion g).push (jointVector.continuous.measurable ht),
    Measure.map_apply jointVector.continuous.measurable ((A.onMomenta g).measurable ht)]
  congr 1

theorem LorentzAction.energy_image (g : Λ) {e K : ℝ} (h : EnergyLipschitz (A.momentum g) K)
    (hk : 0 ≤ K) (x : H) :
    J.cut (K*e) ((A.motion g).W (J.cut e x)) = (A.motion g).W (J.cut e x) := by
  rw [JointSpectrum.cut,(A.motion g).implement _ (energySymbol_bounded _)]
  congr 1
  have hb : BoundedSymbol (energySymbol (K*e) ∘ A.momentum g) :=
    ⟨(energySymbol_bounded _).1.comp (A.motion g).continuous.measurable,1,
      fun _ => energySymbol_unit _ _⟩
  rw [← ContinuousLinearMap.mul_apply,JointSpectrum.cut,← J.mul hb (energySymbol_bounded e)]
  apply congrArg (fun B : H →L[ℂ] H => B x)
  apply J.congr (hb.product (energySymbol_bounded e)) (energySymbol_bounded e)
  intro p hp
  by_cases he : p.1 ≤ e
  · have hl := (h p hp).trans (mul_le_mul_of_nonneg_left he hk)
    simp [energySymbol,he,hl]
  · simp [energySymbol,he]

theorem LorentzAction.motion_inverse (g : Λ) (x : H) :
    (A.motion g).W ((A.motion g⁻¹).W x) = x := by
  rw [← A.product,mul_inv_cancel,A.one]

#print axioms XuGap.LorentzAction.onMomenta_mul
#print axioms XuGap.LorentzAction.vector_push
#print axioms XuGap.LorentzAction.energy_image
#print axioms XuGap.LorentzAction.motion_inverse

end XuGap
