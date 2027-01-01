import ActualPaperNativeRootedScalar432
import ActualPaperNativeRootedForceProperties432
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {n:Side}
def actualPaperNativeMovedFace432(s:Signed)(x:Site n):Cell n≃Cell n:=
    Equiv.ofBijective (Face.send s x) ⟨Face.injective_send s x,Finite.injective_iff_surjective.mp (Face.injective_send s x)⟩
/-- Exact signed transport of the complete native rooted regular array:
same actual residual convention and physical complete touched support. -/
theorem actualPaperNativeRootedScalarMove432(c:Clip)(β:ℝ)(s:Signed)(x:Site n)
    (X Y:ActualNativeStartupHub432 n)(hY:X.val.2=Y.val.2.image (affine s x))(U:Config SU.group n):
    actualPaperNativeRootedScalar432 c β Y (pull s x U)=actualPaperNativeRootedScalar432 c β X U:=by
  unfold actualPaperNativeRootedScalar432
  rw [←Equiv.sum_comp (actualPaperNativeMovedFace432 s x)
      (fun p:Cell n=>if touched p=X.val.2 then actualPaperNativeResidualCoeff432 c β p*residual SU.group p U else 0)]
  apply Finset.sum_congr rfl;intro p _
  change _=(if touched (Face.send s x p)=X.val.2 then _ else 0)
  rw [hY,Work.H03.touched_send]
  have hI:Function.Injective (affine s x):=aff_inj ..
  have hc:(touched (Face.send s x p)).card=(touched p).card:=by
    rw [Work.H03.touched_send,Finset.card_image_of_injective _ hI]
  have he:(touched p).image (affine s x)=(Y.val.2).image (affine s x)↔touched p=Y.val.2:=
    (Finset.image_injective hI).eq_iff
  simp only [he]
  by_cases ht:touched p=Y.val.2
  · rw [if_pos ht,if_pos ht]
    change actualPaperNativeResidualCoeff432 c β p*residual SU.group p (pull s x U)=
      actualPaperNativeResidualCoeff432 c β (Face.send s x p)*residual SU.group (Face.send s x p) U
    unfold actualPaperNativeResidualCoeff432
    rw [hc,residual_send]
  · simp [ht]
/-- Literal complex frozen packet signed pull invariance, not only its
real norm. -/
theorem actualPaperNativeFrozenComplexMove432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n)(s:Signed)(x:Site n)(U:Config SU.group n):
    actualPaperNativeFrozenComplexPacket432 c b z r (I.image (affine s x)) U=
      actualPaperNativeFrozenComplexPacket432 c b z r I (pull s x U):=by
  unfold actualPaperNativeFrozenComplexPacket432
  simp only [spark_transport,←Work.H03.flags_send s x b.threshold U,Finset.image_subset_image_iff (aff_inj ..),
    actualPaperFrozenChargeMove432,actualPaperNativeCutoffComponentMove432]
/-- Exact complete rooted physical force array under actual affine move,
including the invalid guard branch and root multiplicity card. -/
theorem actualPaperNativeRootedForceMove432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(s:Signed)(x:Site n)
    (X Y:ActualNativeStartupForce432 n)
    (hI:X.val.2=Y.val.2.image (affine s x))
    (hD:X.val.1.val.2=Y.val.1.val.2.image (affine s x))(U:Config SU.group n):
    actualPaperNativeRootedForceComplex432 c b z r Y (pull s x U)=
      actualPaperNativeRootedForceComplex432 c b z r X U:=by
  unfold actualPaperNativeRootedForceComplex432
  simp only [hI,hD,spark_transport,region_image,(Finset.image_injective (aff_inj ..)).eq_iff,
    Finset.card_image_of_injective _ (aff_inj ..),actualPaperNativeFrozenComplexMove432]
end
end Paper
#print axioms Paper.actualPaperNativeRootedScalarMove432
#print axioms Paper.actualPaperNativeFrozenComplexMove432
#print axioms Paper.actualPaperNativeRootedForceMove432
