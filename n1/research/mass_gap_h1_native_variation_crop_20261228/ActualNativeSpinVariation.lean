import XuGap.ActualNativeSpin
import XuGap.ActualDiagonalMixedVariation
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (U:Ultrafilter ℕ) (e:ℕ→ℝ) (hp:∀ n,0<e n)
variable (F D:ℕ→Module.End ℂ S.resolution.smooth)
  (hF:OriginalRowModel S e hp F) (hD:OriginalRowModel S e hp D)
theorem actualNativeSpin_variation (z:ℂ) (par:Bool)
    (h:∀ i,D i=(↑(Real.sqrt (e i)⁻¹):ℂ) • gradedDiff (X.fields.susy.spin z) (F i) par):
    gradedDiff ((actualNativeSuperalgebra X e hp U).spin z)
      ((actualRowRapid U S e hp F hF).linear _) par=
      (actualRowRapid U S e hp D hD).linear _:=by
  let A:=actualNativeSpinOp X e hp z
  have h1 (i:ℕ):A.F i*F i+(if par then 1 else -1:ℂ) • (F i*A.F i)=D i:=by
    rw [h i,show A.F i=_ from actualNativeSpinOp_original X e hp z i]
    cases par
    · simp only [Bool.false_eq_true,if_false,gradedDiff,oddDiff,smul_mul_assoc,mul_smul_comm,
        neg_one_smul ℂ,sub_eq_add_neg,smul_add,smul_neg]
      exact congrArg (fun w=> (↑(Real.sqrt (e i)⁻¹):ℂ) • (X.fields.susy.spin z * F i)+w)
        (neg_one_smul ℂ ((↑(Real.sqrt (e i)⁻¹):ℂ) • (F i*X.fields.susy.spin z)))
    · simp only [if_true,gradedDiff,smul_mul_assoc,mul_smul_comm,one_smul,smul_add]
  have hh:=actualDiagonal_mixed_native U S e hp A F D hF hD (if par then 1 else -1) h1
  rw [show A.native hp U=_ from actualNativeSpinOp_native X e hp U z] at hh
  cases par
  · let P:=(actualNativeSuperalgebra X e hp U).spin z
    let f:=(actualRowRapid U S e hp F hF).linear _
    have heq:=congrArg (fun w=>P*f+w) (neg_one_smul ℂ (f*P))
    have ht:=heq.symm.trans hh
    simpa only [gradedDiff,Bool.false_eq_true,if_false,oddDiff,sub_eq_add_neg] using ht
  · simpa only [if_true,one_smul,gradedDiff] using hh

theorem actualNativeSpinP_variation (z:ℂ)
    (h:∀ i,D i=(↑((e i)⁻¹):ℂ) • oddDiff (X.fields.susy.spinP z) (F i)):
    oddDiff ((actualNativeSuperalgebra X e hp U).spinP z)
      ((actualRowRapid U S e hp F hF).linear _)=
      (actualRowRapid U S e hp D hD).linear _:=by
  let A:=actualNativeSpinPOp X e hp z
  have h1 (i:ℕ):A.F i*F i+(-1:ℂ) • (F i*A.F i)=D i:=by
    rw [h i,show A.F i=_ from actualNativeSpinPOp_original X e hp z i]
    simp only [oddDiff,smul_mul_assoc,mul_smul_comm,neg_one_smul ℂ,sub_eq_add_neg,smul_add,smul_neg]
    exact congrArg (fun w=> (↑((e i)⁻¹):ℂ) • (X.fields.susy.spinP z * F i)+w)
      (neg_one_smul ℂ ((↑((e i)⁻¹):ℂ) • (F i*X.fields.susy.spinP z)))
  have hh:=actualDiagonal_mixed_native U S e hp A F D hF hD (-1) h1
  rw [show A.native hp U=_ from actualNativeSpinPOp_native X e hp U z] at hh
  let P:=(actualNativeSuperalgebra X e hp U).spinP z
  let f:=(actualRowRapid U S e hp F hF).linear _
  have heq:=congrArg (fun w=>P*f+w) (neg_one_smul ℂ (f*P))
  have ht:=heq.symm.trans hh
  simpa only [oddDiff,sub_eq_add_neg] using ht

#print axioms XuGap.ActualUltraPreHilbert.actualNativeSpin_variation
#print axioms XuGap.ActualUltraPreHilbert.actualNativeSpinP_variation
end ActualUltraPreHilbert
end XuGap
