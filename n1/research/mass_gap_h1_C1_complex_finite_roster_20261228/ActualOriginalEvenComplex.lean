import XuGap.ActualEvenRealImag
import XuGap.ActualFiniteEvenCentered
noncomputable section
open Set Metric Real
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (B G:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(B u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ)
 (hReg:ActualSeminormRegular S B) (hRegG:ActualSeminormRegular S G)
 {r:ℝ} (hLocal:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 (hLocalG:G∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 (hQ:∀ i:Fin 2,oddDiff (X.fields.susy.Q i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hbar:∀ i:Fin 2,oddDiff (X.fields.susy.bar i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hP:∀ i:Fin 4,oddDiff (X.fields.susy.P i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 (hQG:∀ i:Fin 2,oddDiff (X.fields.susy.Q i) G∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hbarG:∀ i:Fin 2,oddDiff (X.fields.susy.bar i) G∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hPG:∀ i:Fin 4,oddDiff (X.fields.susy.P i) G∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 {E:ℝ} (he:0<E)
omit [CompleteSpace H] in
theorem actualOddDiff_smear_add (A U V:Module.End ℂ S.resolution.smooth):
    oddDiff A (U+V)=oddDiff A U+oddDiff A V:=by
  unfold oddDiff
  noncomm_ring
omit [CompleteSpace H] in
theorem actualOddDiff_smear_sub (A U V:Module.End ℂ S.resolution.smooth):
    oddDiff A (U-V)=oddDiff A U-oddDiff A V:=by
  unfold oddDiff
  rw [mul_sub,sub_mul]
  abel
omit [CompleteSpace H] in
theorem actualOddDiff_smear_smul (A U:Module.End ℂ S.resolution.smooth) (c:ℂ):
    oddDiff A (c • U)=c • oddDiff A U:=by
  unfold oddDiff
  simp [mul_smul_comm,smul_mul_assoc,smul_sub]
include hAdj hReg hRegG hLocal hLocalG hQ hbar hP hQG hbarG hPG in
theorem actualOriginalEven_complexCenteredCrop :
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∃ Y:H→L[ℂ] H,(∀ v:H,Y v=S.cut E (actualCenteredCore X B (X.energy.core he.le v):H))∧
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*Y*S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  let R:=actualEvenReal (S:=S) B G
  let I:=actualEvenImag (S:=S) B G
  let O:=closedBall (0:Momentum) r
  have hR:ActualSeminormRegular S R:=
    ActualUniformSeminormRegular.each S (ActualUniformSeminormRegular.smul S
      (ActualUniformSeminormRegular.add S (ActualUniformSeminormRegular.constant (α:=Unit) S B hReg)
        (ActualUniformSeminormRegular.constant (α:=Unit) S G hRegG)) (1/2:ℂ)) ()
  have hI:ActualSeminormRegular S I:=
    ActualUniformSeminormRegular.each S (ActualUniformSeminormRegular.smul S
      (ActualUniformSeminormRegular.sub S (ActualUniformSeminormRegular.constant (α:=Unit) S B hReg)
        (ActualUniformSeminormRegular.constant (α:=Unit) S G hRegG)) (-Complex.I/2:ℂ)) ()
  have hLr:R∈actualLocalLinearRow X.fields O false:=Submodule.smul_mem _ _ (Submodule.add_mem _ hLocal hLocalG)
  have hLi:I∈actualLocalLinearRow X.fields O false:=Submodule.smul_mem _ _ (Submodule.sub_mem _ hLocal hLocalG)
  have hPr (A:Module.End ℂ S.resolution.smooth) (p:Bool)
      (hA:oddDiff A B∈actualLocalLinearRow X.fields O p)
      (hAg:oddDiff A G∈actualLocalLinearRow X.fields O p):
      oddDiff A R∈actualLocalLinearRow X.fields O p:=by
    unfold R actualEvenReal
    rw [actualOddDiff_smear_smul,actualOddDiff_smear_add]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hA hAg)
  have hPi (A:Module.End ℂ S.resolution.smooth) (p:Bool)
      (hA:oddDiff A B∈actualLocalLinearRow X.fields O p)
      (hAg:oddDiff A G∈actualLocalLinearRow X.fields O p):
      oddDiff A I∈actualLocalLinearRow X.fields O p:=by
    unfold I actualEvenImag
    rw [actualOddDiff_smear_smul,actualOddDiff_smear_sub]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hA hAg)
  obtain ⟨Cr,hCr,hr⟩:=actualFiniteEven_centeredCrop X R hR (actualEvenReal_symm B G hAdj) hLr
    (fun i=>hPr _ true (hQ i) (hQG i)) (fun i=>hPr _ true (hbar i) (hbarG i)) (fun i=>hPr _ false (hP i) (hPG i)) he
  obtain ⟨Ci,hCi,hi⟩:=actualFiniteEven_centeredCrop X I hI (actualEvenImag_symm B G hAdj) hLi
    (fun i=>hPi _ true (hQ i) (hQG i)) (fun i=>hPi _ true (hbar i) (hbarG i)) (fun i=>hPi _ false (hP i) (hPG i)) he
  refine ⟨Cr+Ci,by positivity,fun a b c d δ hd hab hcd=>?_⟩
  obtain ⟨Yr,hYr,hbr⟩:=hr a b c d hd hab hcd
  obtain ⟨Yi,hYi,hbi⟩:=hi a b c d hd hab hcd
  refine ⟨Yr+Complex.I • Yi,fun v=>?_,?_⟩
  · rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hYr,hYi,actualEven_centerRealImag X B G]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul]
    rfl
  · rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,add_mul]
    refine (norm_add_le _ _).trans (add_le_add hbr ?_)
    calc
      _ = ‖Complex.I‖ * ‖S.read (actualTransverseCropSymbol E he.le a b c d)*Yi*S.read (actualTransverseCropSymbol E he.le a b c d)‖ := norm_smul Complex.I _
      _ ≤ _ := by rw [Complex.norm_I,one_mul]; exact hbi
#print axioms XuGap.actualOddDiff_smear_add
#print axioms XuGap.actualOddDiff_smear_sub
#print axioms XuGap.actualOddDiff_smear_smul
#print axioms XuGap.actualOriginalEven_complexCenteredCrop
end XuGap
