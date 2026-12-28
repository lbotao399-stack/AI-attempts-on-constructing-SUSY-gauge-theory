import XuGap.ActualNativeSuperalgebra
import XuGap.ActualNativeGrade
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
theorem actualNativeGrade_charge_odd (b:Bool) (i:Fin 2):
    (actualQOp X e hp b i).native hp U*(actualNativeGrading X e hp U).core=
      -((actualNativeGrading X e hp U).core*(actualQOp X e hp b i).native hp U):=by
  rw [actualNativeGrading_core]
  let A:=actualQOp X e hp b i
  let B:=actualGradeOp X e hp
  have h:=ActualDiagonalOp.quadratic hp U A B B A (actualDiagonalZero S e hp) 1 0 (fun n=>by
    simp only [one_smul,zero_smul]
    cases b
    · simp only [A,B,actualQOp,actualGradeOp,actualOriginalGrade,actualOriginalQ,
        Bool.false_eq_true,if_false,smul_mul_assoc,mul_smul_comm,←smul_add,X.fields.oddQ,
        neg_add_cancel,smul_zero]
    · simp only [A,B,actualQOp,actualGradeOp,actualOriginalGrade,actualOriginalQ,
        if_true,smul_mul_assoc,mul_smul_comm,←smul_add,X.fields.oddBar,neg_add_cancel,smul_zero])
  rw [one_smul,zero_smul,add_eq_zero_iff_eq_neg] at h
  exact h

theorem actualNativeGrade_commP (j:Fin 4):
    Commute ((actualPOp X e hp j).native hp U) (actualNativeGrading X e hp U).core:=by
  rw [actualNativeGrading_core]
  let A:=actualPOp X e hp j
  let B:=actualGradeOp X e hp
  have hc:Commute (X.fields.susy.P j) X.fields.grade.core:=by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact X.generator_map j X.fields.grade.sign v (X.fields.grade.core v) rfl (fun t=>X.grading _)
  have h:=ActualDiagonalOp.quadratic hp U A B B A (actualDiagonalZero S e hp) (-1) 0 (fun n=>by
    have h0:=congrArg (fun v=>A.F n*B.F n+v) (neg_one_smul ℂ (B.F n*A.F n))
    exact h0.trans ((add_eq_zero_iff_eq_neg.mpr (by
      rw [neg_neg]
      exact (hc.smul_left (↑((e n)⁻¹):ℂ)).eq)).trans (zero_smul ℂ _).symm))
  have h0:=congrArg (fun v=>A.native hp U*B.native hp U+v) (neg_one_smul ℂ (B.native hp U*A.native hp U))
  have h1:=h0.symm.trans (h.trans (zero_smul ℂ _))
  change A.native hp U*B.native hp U=B.native hp U*A.native hp U
  exact (add_eq_zero_iff_eq_neg.mp h1).trans (neg_neg _)

def actualNativeWardCore : WardCore (actualNativeSuperalgebra X e hp U) (actualNativeGrading X e hp U):=by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let A:=actualNativeSuperalgebra X e hp U
  have hE:EnergyCut (A.P 0) T.cut:=(actualNativeSuperalgebra_generators X e hp U 0).cutoff
  refine ⟨T.resolution.tower _ hE T.intervals,?_,fun i=>actualNativeGrade_charge_odd X e hp U false i,
    fun i=>actualNativeGrade_charge_odd X e hp U true i⟩
  have hc:Commute (A.P 0) (actualNativeGrading X e hp U).core:=actualNativeGrade_commP X e hp U 0
  exact (Commute.one_left _).add_left hc

#print axioms XuGap.ActualUltraPreHilbert.actualNativeWardCore
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrade_charge_odd
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrade_commP
end ActualUltraPreHilbert
end XuGap
