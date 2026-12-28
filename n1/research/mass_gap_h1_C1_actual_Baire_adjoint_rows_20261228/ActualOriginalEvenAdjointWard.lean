import XuGap.ActualCompactAdjointSpan
import XuGap.ActualOriginalEvenComplex
import XuGap.WeakVariation
noncomputable section
open Set Metric Real
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (B G:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(B u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ)
include hAdj in
theorem actualLocalWard_adjointDiff {O:Set Momentum} {p:Bool}
    (Q R:Module.End ℂ S.resolution.smooth)
    (hQR:∀ u v:S.resolution.smooth,⟪(Q u:H),(v:H)⟫_ℂ=⟪(u:H),(R v:H)⟫_ℂ)
    (hQB:oddDiff Q B∈actualLocalLinearRow X.fields O p):
    oddDiff R G∈actualLocalLinearRow X.fields O p:=by
  have h:∀ u v:S.resolution.smooth,⟪(oddDiff Q B u:H),(v:H)⟫_ℂ=⟪(u:H),((-(oddDiff R G)) v:H)⟫_ℂ:=by
    intro u v
    unfold oddDiff
    simp only [LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,Submodule.coe_sub,Submodule.coe_neg,
      inner_sub_left,inner_sub_right,inner_neg_right,hAdj,hQR]
    ring
  have hh:=actualLocalRow_givenAdj X.fields hQB h
  exact neg_neg (oddDiff R G) ▸ Submodule.neg_mem _ hh
variable (hReg:ActualSeminormRegular S B) (hRegG:ActualSeminormRegular S G)
 {r:ℝ} (hLocal:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 (hQ:∀ i:Fin 2,oddDiff (X.fields.susy.Q i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hbar:∀ i:Fin 2,oddDiff (X.fields.susy.bar i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hP:∀ i:Fin 4,oddDiff (X.fields.susy.P i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 {E:ℝ} (he:0<E)
include hAdj hReg hRegG hLocal hQ hbar hP in
theorem actualOriginalEven_adjointCenteredCrop :
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∃ Y:H→L[ℂ] H,(∀ v:H,Y v=S.cut E (actualCenteredCore X B (X.energy.core he.le v):H))∧
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*Y*S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  exact actualOriginalEven_complexCenteredCrop X B G hAdj hReg hRegG hLocal
    (actualLocalRow_givenAdj X.fields hLocal hAdj) hQ hbar hP
    (fun i=>actualLocalWard_adjointDiff X B G hAdj _ _ (X.fields.susy.adj_bar i) (hbar i))
    (fun i=>actualLocalWard_adjointDiff X B G hAdj _ _ (X.fields.susy.adj i) (hQ i))
    (fun i=>actualLocalWard_adjointDiff X B G hAdj _ _ (X.symmetric i) (hP i)) he
#print axioms XuGap.actualLocalWard_adjointDiff
#print axioms XuGap.actualOriginalEven_adjointCenteredCrop
end XuGap
