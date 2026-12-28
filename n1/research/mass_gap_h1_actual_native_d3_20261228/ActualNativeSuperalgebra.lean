import XuGap.ActualOriginalScaledSUSY
import XuGap.ActualNativeMomentumGenerator
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (X:ContinuumSector S L ι) (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
def actualNativeSuperalgebra : Superalgebra (actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth where
  dense:=(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.dense
  P:=fun j=>(actualPOp X e hp j).native hp U
  Q:=fun i=>(actualQOp X e hp false i).native hp U
  bar:=fun i=>(actualQOp X e hp true i).native hp U
  adj:=fun i x y=>ActualDiagonalOp.formal S e hp U _ _ (actualQOp_adjoint X e hp i) x y
  mixed:=by
    intro i j
    let A:=actualQOp X e hp false i
    let B:=actualQOp X e hp true j
    have h:=ActualDiagonalOp.quadratic hp U A B B A (actualBispinorOp X e hp i j) 1 2 (fun n=>by
      simpa using actualQOp_mixed X e hp i j n)
    rw [one_smul,actualBispinorOp_native X e hp U i j] at h
    exact h
  qq:=by
    intro i j
    let A:=actualQOp X e hp false i
    let B:=actualQOp X e hp false j
    have h:=ActualDiagonalOp.quadratic hp U A B B A (actualDiagonalZero S e hp) 1 0 (fun n=>by
      simpa using actualQOp_qq X e hp false i j n)
    simpa using h
  bb:=by
    intro i j
    let A:=actualQOp X e hp true i
    let B:=actualQOp X e hp true j
    have h:=ActualDiagonalOp.quadratic hp U A B B A (actualDiagonalZero S e hp) 1 0 (fun n=>by
      simpa using actualQOp_qq X e hp true i j n)
    simpa using h
  commQ:=by
    intro j i
    let A:=actualPOp X e hp j
    let B:=actualQOp X e hp false i
    have h:=ActualDiagonalOp.quadratic hp U A B B A (actualDiagonalZero S e hp) (-1) 0 (fun n=>by
      have h0:=congrArg (fun v=>A.F n*B.F n+v) (neg_one_smul ℂ (B.F n*A.F n))
      exact h0.trans ((add_eq_zero_iff_eq_neg.mpr (by
        rw [neg_neg]
        exact (actualQOp_commP X e hp false j i n).eq)).trans (zero_smul ℂ _).symm))
    have h0:=congrArg (fun v=>A.native hp U*B.native hp U+v) (neg_one_smul ℂ (B.native hp U*A.native hp U))
    have h1:=h0.symm.trans (h.trans (zero_smul ℂ _))
    exact (by
      change A.native hp U*B.native hp U=B.native hp U*A.native hp U
      exact (add_eq_zero_iff_eq_neg.mp h1).trans (neg_neg _))
  commBar:=by
    intro j i
    let A:=actualPOp X e hp j
    let B:=actualQOp X e hp true i
    have h:=ActualDiagonalOp.quadratic hp U A B B A (actualDiagonalZero S e hp) (-1) 0 (fun n=>by
      have h0:=congrArg (fun v=>A.F n*B.F n+v) (neg_one_smul ℂ (B.F n*A.F n))
      exact h0.trans ((add_eq_zero_iff_eq_neg.mpr (by
        rw [neg_neg]
        exact (actualQOp_commP X e hp true j i n).eq)).trans (zero_smul ℂ _).symm))
    have h0:=congrArg (fun v=>A.native hp U*B.native hp U+v) (neg_one_smul ℂ (B.native hp U*A.native hp U))
    have h1:=h0.symm.trans (h.trans (zero_smul ℂ _))
    exact (by
      change A.native hp U*B.native hp U=B.native hp U*A.native hp U
      exact (add_eq_zero_iff_eq_neg.mp h1).trans (neg_neg _))

theorem actualNativeSuperalgebra_generators (j:Fin 4):
    IsTranslationGenerator (actualJointSpectrum U S e (fun n=>(hp n).le) hp) j
      ((actualNativeSuperalgebra X e hp U).P j) :=
  actualNativeP_generator X U e hp j
#print axioms XuGap.ActualUltraPreHilbert.actualNativeSuperalgebra
#print axioms XuGap.ActualUltraPreHilbert.actualNativeSuperalgebra_generators
end ActualUltraPreHilbert
end XuGap
