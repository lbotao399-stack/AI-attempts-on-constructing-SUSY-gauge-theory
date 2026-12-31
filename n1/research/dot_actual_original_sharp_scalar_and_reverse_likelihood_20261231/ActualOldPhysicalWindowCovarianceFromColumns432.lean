import ActualOldAllChannelSignedRowGramCovariance432
import ActualOldHeldUsedOrthogonalPhysicalIntegral432

/-! Literal original (10.18),(10.19) actual column matrix,
active symmetrized covariance, and actual mean. A transformed
whole source color block really shares one patch. The complete
column intertwiner is the finite per-patch inverse calculation,
not an independently fitted covariance. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 ActualSelectedGramWindowBinding851
open scoped Matrix BigOperators
noncomputable section
variable {I G RR:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype RR]

def actualOldPhysicalFullColumnMatrix432(w:Windows I G)(A:Rows G RR):Matrix G I ℝ:=
  fun x i=>w.entry A i x

def actualOldPhysicalActiveEmbedding432(w:Windows I G):Matrix G I ℝ:=
  fun x i=>if x=w.loc i then 1 else 0

def actualOldPhysicalActiveColumnMatrix432(w:Windows I G)(A:Rows G RR):Matrix I I ℝ:=
  fun j i=>w.entry A i (w.loc j)

theorem actualOldPhysicalActiveColumnProduct432(w:Windows I G)(A:Rows G RR):
    actualOldPhysicalActiveColumnMatrix432 w A=
      (actualOldPhysicalActiveEmbedding432 w).transpose*
        actualOldPhysicalFullColumnMatrix432 w A:=by
  classical
  ext j i
  unfold actualOldPhysicalActiveColumnMatrix432 actualOldPhysicalActiveEmbedding432
    actualOldPhysicalFullColumnMatrix432
  rw [Matrix.mul_apply,Finset.sum_eq_single (w.loc j)]
  · simp
  · intro x _ hx;simp [hx]
  · simp

theorem actualOldPhysicalWindowCovSym432(w:Windows I G)(A:Rows G RR):
    w.cov A=(1/2:ℝ) • (actualOldPhysicalActiveColumnMatrix432 w A+
      (actualOldPhysicalActiveColumnMatrix432 w A).transpose):=by
  ext i j
  simp [Windows.cov,actualOldPhysicalActiveColumnMatrix432,Matrix.transpose_apply]
  ring

theorem actualOldPhysicalWindowMeanFull432(w:Windows I G)(A:Rows G RR):
    w.mean A=-(actualOldPhysicalFullColumnMatrix432 w A).transpose.mulVec
      (fullSelectedSource w A):=by
  classical
  funext i
  unfold Windows.mean actualOldPhysicalFullColumnMatrix432 Matrix.mulVec dotProduct
  simp only [Pi.neg_apply,Matrix.transpose_apply]
  congr 1
  rw [←Finset.sum_filter]
  simp only [Windows.entry]
  rw [Finset.sum_subset] 
  · exact (Finset.sum_attach _ _).symm
  · simp
  · intro x hx hnot;simp [hnot]
  
/-- Exact block-column transport for the literal original
window columns, then actual C and mean. hCol is derived by
true same-link full patches and original principal inverse
conjugation, hEmb by actual active block overlap map. -/
theorem actualOldPhysicalWindowCovarianceFromColumns432
    (w w':Windows I G)(A A':Rows G RR)(O:Matrix G G ℝ)(P:Matrix I I ℝ)
    (hP:P.transpose*P=1)(hP':P*P.transpose=1)
    (hCol:actualOldPhysicalFullColumnMatrix432 w' A'*P=
      O*actualOldPhysicalFullColumnMatrix432 w A)
    (hEmb:(actualOldPhysicalActiveEmbedding432 w').transpose*O=
      P*(actualOldPhysicalActiveEmbedding432 w).transpose):
    w'.cov A'=P*(w.cov A)*P.transpose:=by
  have hR:actualOldPhysicalActiveColumnMatrix432 w' A'=
      P*actualOldPhysicalActiveColumnMatrix432 w A*P.transpose:=by
    rw [actualOldPhysicalActiveColumnProduct432,actualOldPhysicalActiveColumnProduct432]
    calc
      _=(actualOldPhysicalActiveEmbedding432 w').transpose*
        (actualOldPhysicalFullColumnMatrix432 w' A'*P)*P.transpose:=by
          simp [Matrix.mul_assoc,hP']
      _=P*(actualOldPhysicalActiveEmbedding432 w).transpose*
        actualOldPhysicalFullColumnMatrix432 w A*P.transpose:=by
          rw [hCol,←Matrix.mul_assoc,hEmb]
      _=_:=by simp [Matrix.mul_assoc]
  rw [actualOldPhysicalWindowCovSym432,actualOldPhysicalWindowCovSym432,hR]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_add,Matrix.add_mul]
  simp [Matrix.mul_assoc]

theorem actualOldPhysicalWindowMeanFromColumns432
    (w w':Windows I G)(A A':Rows G RR)(O:Matrix G G ℝ)(P:Matrix I I ℝ)
    (hO:O.transpose*O=1)(hP:P*P.transpose=1)
    (hCol:actualOldPhysicalFullColumnMatrix432 w' A'*P=
      O*actualOldPhysicalFullColumnMatrix432 w A)
    (hSrc:fullSelectedSource w' A'=O.mulVec (fullSelectedSource w A)):
    w'.mean A'=P.mulVec (w.mean A):=by
  have hR:actualOldPhysicalFullColumnMatrix432 w' A'=
      O*actualOldPhysicalFullColumnMatrix432 w A*P.transpose:=by
    rw [←hCol,Matrix.mul_assoc,hP,Matrix.mul_one]
  rw [actualOldPhysicalWindowMeanFull432,actualOldPhysicalWindowMeanFull432,hSrc,hR]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mulVec_mulVec,Matrix.mulVec_neg]
  congr 1
  calc
    _=P*(actualOldPhysicalFullColumnMatrix432 w A).transpose*(O.transpose*O):=by simp [Matrix.mul_assoc]
    _=_:=by simp [hO]

end
end Step17Source.Occupied.Marked