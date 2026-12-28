import XuGap.ActualOriginalLocalRoster
import XuGap.ActualOriginalWardSpanClosure
import XuGap.ActualScaledPointSample
noncomputable section
open Set Metric Filter Topology
namespace XuGap
theorem actualScaleProfile_support_ball (e : ℝ) (he : 0<e) (f:SpaceTest) {R:ℝ}
    (h : tsupport f⊆closedBall 0 R) : tsupport (actualScaleProfile e f)⊆closedBall 0 (e⁻¹*R) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hx' : e • x∈Function.support f := by
    intro h0
    apply hx
    rw [actualScaleProfile_apply e he f x,h0,smul_zero]
  have hB := h (subset_closure hx')
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg he.le] at hB
  rw [mem_closedBall,dist_zero_right]
  exact (le_div_iff₀ he).2 (by simpa [mul_comm] using hB) |>.trans_eq (by rw [div_eq_mul_inv,mul_comm])

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {T : JointSpectrum H} (X : ContinuumSector T L ι)

theorem actualScaledSmear_localRow (i:ι) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (hR:tsupport f⊆closedBall 0 4) (e:ℝ) (he:0<e) (a:ℂ) (x:Momentum) :
    T.shiftCore x (a • (X.fields.smear i (actualScaleProfile e f)).act)∈
      actualLocalLinearRow X.fields (closedBall x (4*e⁻¹)) (X.fields.parity i) := by
  have h1 := actualScaleProfile_compact e he f hf
  have h2 := actualScaleProfile_support_ball e he f hR
  have hs : tsupport (actualTestShift x (actualScaleProfile e f))⊆closedBall x (4*e⁻¹) := by
    rw [mul_comm]
    exact actualContinuumSmear_shift_tsupport _ x h2
  have hmem : (X.fields.smear i (actualTestShift x (actualScaleProfile e f))).act∈
      actualLocalLinearRow X.fields (closedBall x (4*e⁻¹)) (X.fields.parity i) :=
    Submodule.subset_span ⟨i,actualTestShift x (actualScaleProfile e f),
      actualTestShift_compact _ h1 x,hs,rfl,rfl⟩
  have heq : T.shiftCore x (a • (X.fields.smear i (actualScaleProfile e f)).act)=
      a • (X.fields.smear i (actualTestShift x (actualScaleProfile e f))).act := by
    rw [actualContinuumSmear_shift X i _ h1 x]
    unfold JointSpectrum.shiftCore
    simp only [mul_smul_comm,smul_mul_assoc]
  rw [heq]
  exact Submodule.smul_mem _ a hmem

theorem actualScaledOriginalLocalRoster (i:ι) (f g:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (hg:HasCompactSupport (⇑g:Momentum→ℂ))
    (hRf:tsupport f⊆closedBall 0 4) (hRg:tsupport g⊆closedBall 0 4)
    (e:ℝ) (he:0<e) (a b:ℂ)
    (hW : ∀ x:Momentum,∀ z:ℂ,∀ q:Bool,∀ j:ι,∀ k:SpaceTest,
      HasCompactSupport (⇑k:Momentum→ℂ)→tsupport k⊆closedBall x (4*e⁻¹)→X.fields.parity j=q →
      gradedDiff (X.fields.susy.spin z) (X.fields.smear j k).act q∈
        actualLocalLinearRow X.fields (closedBall x (4*e⁻¹)) (!q)) :
    ActualOriginalLocalRoster X (a • (X.fields.smear i (actualScaleProfile e f)).act)
      (b • (X.fields.smear (X.fields.conjugate i) (actualScaleProfile e g)).act) (X.fields.parity i) e⁻¹ := by
  let F:=a • (X.fields.smear i (actualScaleProfile e f)).act
  let G:=b • (X.fields.smear (X.fields.conjugate i) (actualScaleProfile e g)).act
  have hF (x:Momentum) : T.shiftCore x F∈actualLocalLinearRow X.fields (closedBall x (4*e⁻¹)) (X.fields.parity i) :=
    actualScaledSmear_localRow X i f hf hRf e he a x
  have hG (x:Momentum) : T.shiftCore x G∈actualLocalLinearRow X.fields (closedBall x (4*e⁻¹)) (X.fields.parity i) := by
    rw [← X.fields.same i]
    exact actualScaledSmear_localRow X (X.fields.conjugate i) g hg hRg e he b x
  refine ⟨fun x=>⟨hF x,hG x⟩,fun x z=>?_,fun x z=>?_⟩
  · exact ⟨actualLocalWard_span X.fields _ _ _ (hW x z _) (hF x),
      actualLocalWard_span X.fields _ _ _ (hW x z _) (hG x)⟩
  · exact ⟨actualLocalWard_second X.fields _ _ _ (hW x z) (hF x),
      actualLocalWard_second X.fields _ _ _ (hW x z) (hG x)⟩

#print axioms XuGap.actualScaleProfile_support_ball
#print axioms XuGap.actualScaledSmear_localRow
#print axioms XuGap.actualScaledOriginalLocalRoster
end XuGap