import XuGap.ActualGradeOp
import XuGap.ActualDiagonalLinear
import XuGap.ActualDiagonalAdjoint
import XuGap.ActualNativeChargeRaw
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (X:ContinuumSector S L ι) (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
def actualQOp (b:Bool) (i:Fin 2):ActualDiagonalOp S e where
  F:=actualOriginalQ X e b i
  degree:=1
  raw:=actualOriginalQ_rawEq13 X e hp b i
  cut:=actualOriginalQ_cut X e hp b i
def actualPOp (j:Fin 4):ActualDiagonalOp S e where
  F:=actualOriginalP X e j
  degree:=1
  raw:=actualOriginalP_rawEq13 X e hp j
  cut:=actualOriginalP_cut X e j

theorem actualQOp_adjoint (i:Fin 2) (n:ℕ) (x y:S.resolution.smooth):
    ⟪((actualQOp X e hp false i).F n x:H),(y:H)⟫_ℂ=
      ⟪(x:H),((actualQOp X e hp true i).F n y:H)⟫_ℂ:=by
  simp only [actualQOp,actualOriginalQ,Bool.false_eq_true,if_false,if_true,LinearMap.smul_apply,
    Submodule.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact congrArg (fun z:ℂ=>(↑(Real.sqrt (e n)⁻¹):ℂ)*z) (X.fields.susy.adj i x y)

theorem actualQOp_qq (b:Bool) (i j:Fin 2) (n:ℕ):
    (actualQOp X e hp b i).F n*(actualQOp X e hp b j).F n+
      (actualQOp X e hp b j).F n*(actualQOp X e hp b i).F n=0:=by
  cases b
  · simp only [actualQOp,actualOriginalQ,Bool.false_eq_true,if_false,smul_mul_assoc,mul_smul_comm,
      ← smul_add, X.fields.susy.qq,smul_zero]
  · simp only [actualQOp,actualOriginalQ,if_true,smul_mul_assoc,mul_smul_comm,
      ← smul_add,X.fields.susy.bb,smul_zero]

theorem actualQOp_commP (b:Bool) (j:Fin 4) (i:Fin 2) (n:ℕ):
    Commute ((actualPOp X e hp j).F n) ((actualQOp X e hp b i).F n) :=by
  cases b
  · exact ((X.fields.susy.commQ j i).smul_left _).smul_right _
  · exact ((X.fields.susy.commBar j i).smul_left _).smul_right _

def actualBispinorOp (i j:Fin 2):ActualDiagonalOp S e :=
  if i=j then
    if i=0 then (actualPOp X e hp 0).addSmul (actualPOp X e hp 3) 1
    else (actualPOp X e hp 0).addSmul (actualPOp X e hp 3) (-1)
  else if i=0 then (actualPOp X e hp 1).addSmul (actualPOp X e hp 2) (-Complex.I)
  else (actualPOp X e hp 1).addSmul (actualPOp X e hp 2) Complex.I

theorem actualBispinorOp_original (i j:Fin 2) (n:ℕ):
    (actualBispinorOp X e hp i j).F n=
      (↑((e n)⁻¹):ℂ) • bispinor X.fields.susy.P i j:=by
  unfold actualBispinorOp bispinor
  split_ifs <;> simp [ActualDiagonalOp.addSmul,actualPOp,actualOriginalP,smul_add,sub_eq_add_neg,smul_smul,mul_comm]

theorem actualBispinorOp_native (i j:Fin 2):
    (actualBispinorOp X e hp i j).native hp U=
      bispinor (fun k=>(actualPOp X e hp k).native hp U) i j:=by
  unfold actualBispinorOp bispinor
  split_ifs <;> simp only [ActualDiagonalOp.native_addSmul,one_smul,sub_eq_add_neg]
  · exact congrArg (fun v=> (actualPOp X e hp 0).native hp U+v) (neg_one_smul ℂ ((actualPOp X e hp 3).native hp U))
  · exact congrArg (fun v=> (actualPOp X e hp 1).native hp U+v) (neg_smul Complex.I ((actualPOp X e hp 2).native hp U))

theorem actualQOp_mixed (i j:Fin 2) (n:ℕ):
    (actualQOp X e hp false i).F n*(actualQOp X e hp true j).F n+
      (actualQOp X e hp true j).F n*(actualQOp X e hp false i).F n=
        (2:ℂ) • (actualBispinorOp X e hp i j).F n:=by
  rw [actualBispinorOp_original]
  simp only [actualQOp,actualOriginalQ,Bool.false_eq_true,if_false,if_true,smul_mul_assoc,mul_smul_comm,
    ←smul_add,X.fields.susy.mixed,smul_smul]
  rw [show (↑(Real.sqrt (e n)⁻¹):ℂ)*↑(Real.sqrt (e n)⁻¹)=↑((e n)⁻¹) by
    rw [←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (inv_nonneg.mpr (hp n).le)]]
  congr 1
  ring_nf

#print axioms XuGap.ActualUltraPreHilbert.actualQOp_adjoint
#print axioms XuGap.ActualUltraPreHilbert.actualQOp_qq
#print axioms XuGap.ActualUltraPreHilbert.actualQOp_commP
#print axioms XuGap.ActualUltraPreHilbert.actualBispinorOp_original
#print axioms XuGap.ActualUltraPreHilbert.actualBispinorOp_native
#print axioms XuGap.ActualUltraPreHilbert.actualQOp_mixed
end ActualUltraPreHilbert
end XuGap
