import XuGap.ActualScaledOriginalLocalRoster
import XuGap.ActualConjugateSpaceTest

noncomputable section
open Set Metric
namespace XuGap

theorem actualDiamond_support_radius (η : ℝ) (f : SpaceTest)
    (hf : tsupport ⇑f ⊆ {x:Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<η}) :
    HasCompactSupport (⇑f:Momentum→ℂ) ∧ tsupport ⇑f⊆closedBall 0 η := by
  have hB : tsupport ⇑f⊆closedBall 0 η := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (actualCoordinate_norm x).trans (hf hx).le
  exact ⟨(isCompact_closedBall (0:Momentum) η).of_isClosed_subset isClosed_closure hB,hB⟩

theorem actualApart_smul_image {O V : Set Momentum} (h : apart O V) (a : ℝ) (ha : 0<a) :
    apart ((fun x : Momentum => a • x) '' O) ((fun x : Momentum => a • x) '' V) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have h' := h x hx y hy
  change 2*((a • x) 0-(a • y) 0)^2 < ‖a • x-a • y‖^2
  change 2*(a*x 0-a*y 0)^2 < ‖a • x-a • y‖^2
  rw [←mul_sub,←smul_sub,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
  rw [mul_pow]
  have he := mul_lt_mul_of_pos_left h' (sq_pos_of_pos ha)
  nlinarith only [he]

theorem actualScaledBall_subset_image (a : ℝ) (ha:0<a) (x:Momentum) (r:ℝ) :
    closedBall (a • x) (a*r) ⊆ ((fun y:Momentum=>a • y) '' closedBall x r) := by
  intro y hy
  refine ⟨a⁻¹ • y,?_,by change a • (a⁻¹ • y)=y; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]⟩
  rw [mem_closedBall,dist_eq_norm] at hy ⊢
  have hx : a⁻¹ • y-x=a⁻¹ • (y-a • x) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rw [hx,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  calc
    _ ≤ a⁻¹*(a*r) :=mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)
    _ = r := by rw [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]

theorem actualApart_scaled_balls {x y : Momentum} {r : ℝ}
    (h : apart (closedBall x r) (closedBall y r)) (a : ℝ) (ha:0<a) :
    apart (closedBall (a • x) (a*r)) (closedBall (a • y) (a*r)) :=
  apart_mono (actualApart_smul_image h a ha)
    (actualScaledBall_subset_image a ha x r) (actualScaledBall_subset_image a ha y r)

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {T : JointSpectrum H} (X : ContinuumSector T L ι)

theorem actualScaledSmear_localRow_radius (i:ι) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R) (e:ℝ) (he:0<e) (a:ℂ) (x:Momentum) :
    T.shiftCore x (a • (X.fields.smear i (actualScaleProfile e f)).act)∈
      actualLocalLinearRow X.fields (closedBall x (e⁻¹*R)) (X.fields.parity i) := by
  have h1 := actualScaleProfile_compact e he f hf
  have h2 := actualScaleProfile_support_ball e he f hR
  have hs : tsupport (actualTestShift x (actualScaleProfile e f))⊆closedBall x (e⁻¹*R) :=
    actualContinuumSmear_shift_tsupport _ x h2
  have hm : (X.fields.smear i (actualTestShift x (actualScaleProfile e f))).act∈
      actualLocalLinearRow X.fields (closedBall x (e⁻¹*R)) (X.fields.parity i) :=
    Submodule.subset_span ⟨i,actualTestShift x (actualScaleProfile e f),
      actualTestShift_compact _ h1 x,hs,rfl,rfl⟩
  have heq : T.shiftCore x (a • (X.fields.smear i (actualScaleProfile e f)).act)=
      a • (X.fields.smear i (actualTestShift x (actualScaleProfile e f))).act := by
    rw [actualContinuumSmear_shift X i _ h1 x]
    unfold JointSpectrum.shiftCore
    simp only [mul_smul_comm,smul_mul_assoc]
  rw [heq]
  exact Submodule.smul_mem _ a hm

#print axioms XuGap.actualDiamond_support_radius
#print axioms XuGap.actualApart_smul_image
#print axioms XuGap.actualScaledBall_subset_image
#print axioms XuGap.actualApart_scaled_balls
#print axioms XuGap.actualScaledSmear_localRow_radius
end XuGap
