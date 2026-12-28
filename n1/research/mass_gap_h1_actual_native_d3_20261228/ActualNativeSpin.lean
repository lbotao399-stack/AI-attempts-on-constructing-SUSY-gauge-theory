import XuGap.ActualNativeSuperalgebra
noncomputable section
open scoped ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
def actualNativeSpinOp (z:ℂ):ActualDiagonalOp S e :=
  ((actualQOp X e hp false 0).addSmul (actualQOp X e hp false 1) z).addSmul
    ((actualQOp X e hp true 0).addSmul (actualQOp X e hp true 1) (conj z)) 1
def actualNativeSpinPOp (z:ℂ):ActualDiagonalOp S e :=
  (((actualBispinorOp X e hp 0 0).addSmul (actualBispinorOp X e hp 0 1) (conj z)).addSmul
    (actualBispinorOp X e hp 1 0) z).addSmul (actualBispinorOp X e hp 1 1) (z*conj z)

theorem actualNativeSpinOp_original (z:ℂ) (n:ℕ):
    (actualNativeSpinOp X e hp z).F n=(↑(Real.sqrt (e n)⁻¹):ℂ) • X.fields.susy.spin z:=by
  simp [actualNativeSpinOp,ActualDiagonalOp.addSmul,actualQOp,actualOriginalQ,
    Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,smul_add,smul_smul,mul_comm]

theorem actualNativeSpinPOp_original (z:ℂ) (n:ℕ):
    (actualNativeSpinPOp X e hp z).F n=(↑((e n)⁻¹):ℂ) • X.fields.susy.spinP z:=by
  simp [actualNativeSpinPOp,ActualDiagonalOp.addSmul,actualBispinorOp_original,Superalgebra.spinP,
    smul_add,smul_smul,mul_comm]

theorem actualNativeSpinOp_native (z:ℂ):
    (actualNativeSpinOp X e hp z).native hp U=(actualNativeSuperalgebra X e hp U).spin z:=by
  simp [actualNativeSpinOp,ActualDiagonalOp.native_addSmul,actualNativeSuperalgebra,
    Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar]

theorem actualNativeSpinPOp_native (z:ℂ):
    (actualNativeSpinPOp X e hp z).native hp U=(actualNativeSuperalgebra X e hp U).spinP z:=by
  simp [actualNativeSpinPOp,ActualDiagonalOp.native_addSmul,actualBispinorOp_native,
    actualNativeSuperalgebra,Superalgebra.spinP]

#print axioms XuGap.ActualUltraPreHilbert.actualNativeSpinOp_original
#print axioms XuGap.ActualUltraPreHilbert.actualNativeSpinPOp_original
#print axioms XuGap.ActualUltraPreHilbert.actualNativeSpinOp_native
#print axioms XuGap.ActualUltraPreHilbert.actualNativeSpinPOp_native
end ActualUltraPreHilbert
end XuGap
