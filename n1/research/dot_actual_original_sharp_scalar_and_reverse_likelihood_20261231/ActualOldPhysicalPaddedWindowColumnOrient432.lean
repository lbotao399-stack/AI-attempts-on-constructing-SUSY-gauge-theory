import ActualOldPhysicalWindowCovarianceFromColumns432

/-! Complete original own-window column covariance using identity
padding of the true principal Gram to the full physical coordinate
space. Padding is proof only, not a new covariance. Every source
color of one physical link has the SAME actual midpoint patch.
The resulting finite matrix relation is exact, not an estimated
comparison of two unrelated window laws. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
noncomputable section
variable {I G RR:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype RR]
variable (w:Windows I G)(A:Rows G RR)

def actualOldPaddedWindowGram432(i:I):Matrix G G ℝ:=
  fun x y=>if x∈w.patch i ∧ y∈w.patch i then fullSelectedGram w A x y
    else if x=y then 1 else 0

/-- The actual original window entry already vanishes outside its
true patch; its padded full-coordinate equation has the same one
physical active unit source, never a principal precision cut. -/
def actualOldPaddedWindowPatchDiag432(i:I):Matrix G G ℝ:=
  fun x y=>if x∈w.patch i ∧ x=y then 1 else 0

/-- Exact identity padding of one physical window, with D_i
the complete midpoint patch projection (all colors). -/
theorem actualOldPaddedWindowDiagFormula432(i:I):
    actualOldPaddedWindowGram432 w A i=
      actualOldPaddedWindowPatchDiag432 w i*fullSelectedGram w A*
      actualOldPaddedWindowPatchDiag432 w i+
      1-actualOldPaddedWindowPatchDiag432 w i:=by
  classical
  ext x y
  simp only [Matrix.mul_apply,actualOldPaddedWindowPatchDiag432,
    actualOldPaddedWindowGram432,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply]
  by_cases hx:x∈w.patch i <;> by_cases hy:y∈w.patch i <;>
    by_cases hxy:x=y <;> simp [hx,hy,hxy] <;> ring

theorem actualOldPaddedWindowEntrySolve432(i:I)
    (hInv:w.gram A i*(w.gram A i)⁻¹=1)(x:G):
    ∑y:G,actualOldPaddedWindowGram432 w A i x y*w.entry A i y=
      if x=w.loc i then 1 else 0:=by
  classical
  by_cases hx:x∈w.patch i
  · have hs:=congrFun (congrFun hInv ⟨x,hx⟩) (w.origin i)
    simp only [Matrix.mul_apply,Matrix.one_apply,Windows.col] at hs
    calc
      _=∑y:w.patch i,fullSelectedGram w A x y.val*w.col A i y:=by
        simp only [actualOldPaddedWindowGram432,Windows.entry,hx,true_and]
        rw [←Finset.sum_filter]
        exact (Finset.sum_attach _ _).symm
      _=_:=by
        simpa [actualGramPrincipal,windowEmbedding,Windows.origin,Matrix.one_apply,Windows.col] using hs
  · have hloc:x≠w.loc i:=fun h=>hx (h ▸ w.center i)
    simp only [actualOldPaddedWindowGram432,hx,false_and,if_false,hloc]
    rw [Finset.sum_eq_single x]
    · simp [Windows.entry,hx]
    · intro y _ hy;simp [hy.symm]
    · simp

theorem actualOldPaddedWindowEntryInv432(i:I)
    (hInv:w.gram A i*(w.gram A i)⁻¹=1)
    (hPad:(actualOldPaddedWindowGram432 w A i)⁻¹*
      actualOldPaddedWindowGram432 w A i=1)(x:G):
    w.entry A i x=(actualOldPaddedWindowGram432 w A i)⁻¹ x (w.loc i):=by
  classical
  have hs: (actualOldPaddedWindowGram432 w A i).mulVec (w.entry A i)=
    (fun x:G=>if x=w.loc i then 1 else 0):=by
    funext y
    exact actualOldPaddedWindowEntrySolve432 w A i hInv y
  have ht:=congrArg (fun z:G→ℝ=>(actualOldPaddedWindowGram432 w A i)⁻¹.mulVec z) hs
  rw [Matrix.mulVec_mulVec,hPad,Matrix.one_mulVec] at ht
  have hh:=congrFun ht x
  simpa [Matrix.mulVec,dotProduct,Finset.sum_ite_eq',Finset.mem_univ] using hh

variable (w':Windows I G)(A':Rows G RR)
variable (O:Matrix G G ℝ)(P:Matrix I I ℝ)
variable (hO:O.transpose*O=1)(hO':O*O.transpose=1)
variable (hP:P.transpose*P=1)(hP':P*P.transpose=1)

/-- Actual patch covariance from full same selected Gram and the
TRUE complete-link midpoint patch map. Q is not an independent
per-window fit. -/
theorem actualOldPaddedWindowPatchOrient432(i j:I)
    (hGram:fullSelectedGram w' A'=O*fullSelectedGram w A*O.transpose)
    (hD:actualOldPaddedWindowPatchDiag432 w' i*O=
      O*actualOldPaddedWindowPatchDiag432 w j):
    actualOldPaddedWindowGram432 w' A' i=
      O*actualOldPaddedWindowGram432 w A j*O.transpose:=by
  have hDt:O.transpose*actualOldPaddedWindowPatchDiag432 w' i=
      actualOldPaddedWindowPatchDiag432 w j*O.transpose:=by
    have h:=congrArg Matrix.transpose hD
    have hd:∀(v:Windows I G)(k:I),(actualOldPaddedWindowPatchDiag432 v k).transpose=
      actualOldPaddedWindowPatchDiag432 v k:=by
      intro v k
      ext x y
      by_cases he:x=y <;> simp [actualOldPaddedWindowPatchDiag432,he,Ne.symm he]
    simpa [Matrix.transpose_mul,hd] using h
  have hd':actualOldPaddedWindowPatchDiag432 w' i=
    O*actualOldPaddedWindowPatchDiag432 w j*O.transpose:=by
    rw [←hD,Matrix.mul_assoc,hO',Matrix.mul_one]
  rw [actualOldPaddedWindowDiagFormula432,actualOldPaddedWindowDiagFormula432,hGram,hd']
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
  rw [←hO']
  congr 2
  simp [Matrix.mul_assoc,←Matrix.mul_assoc O.transpose O,hO]

/-- Correct actual inverse relation for each matched whole color
block. A P i j nonzero can mix three source colors, so it requires
the same own patch, never merely one physical coordinate. -/
theorem actualOldPaddedWindowInverseOrient432(i j:I)
    (hA:actualOldPaddedWindowGram432 w' A' i=
      O*actualOldPaddedWindowGram432 w A j*O.transpose)
    (hInv:actualOldPaddedWindowGram432 w A j*
      (actualOldPaddedWindowGram432 w A j)⁻¹=1):
    (actualOldPaddedWindowGram432 w' A' i)⁻¹=
      O*(actualOldPaddedWindowGram432 w A j)⁻¹*O.transpose:=by
  apply Matrix.inv_eq_right_inv
  rw [hA]
  calc
    _=O*actualOldPaddedWindowGram432 w A j*(O.transpose*O)*
      (actualOldPaddedWindowGram432 w A j)⁻¹*O.transpose:=by simp [Matrix.mul_assoc]
    _=1:=by rw [hO,Matrix.mul_one,←Matrix.mul_assoc O,hInv,Matrix.mul_one,hO']

/-- Coordinatewise true whole padded-column identity, using the
actual active embedding and actual full physical signed block.
hPatch is the physical same own-window conjugation, derived
from complete midpoint patches and full selected Gram. -/
theorem actualOldPhysicalFullColumnOrient432
    (hW:∀i,w.gram A i*(w.gram A i)⁻¹=1)
    (hW':∀i,w'.gram A' i*(w'.gram A' i)⁻¹=1)
    (hPad:∀i,(actualOldPaddedWindowGram432 w A i)⁻¹*
      actualOldPaddedWindowGram432 w A i=1)
    (hPad':∀i,(actualOldPaddedWindowGram432 w' A' i)⁻¹*
      actualOldPaddedWindowGram432 w' A' i=1)
    (hPadR:∀i,actualOldPaddedWindowGram432 w A i*
      (actualOldPaddedWindowGram432 w A i)⁻¹=1)
    (hPatch:∀i j,P i j≠0→actualOldPaddedWindowGram432 w' A' i=
      O*actualOldPaddedWindowGram432 w A j*O.transpose)
    (hE:actualOldPhysicalActiveEmbedding432 w'*P=
      O*actualOldPhysicalActiveEmbedding432 w):
    actualOldPhysicalFullColumnMatrix432 w' A'*P=
      O*actualOldPhysicalFullColumnMatrix432 w A:=by
  classical
  ext x j
  let Z:=O*(actualOldPaddedWindowGram432 w A j)⁻¹*O.transpose
  have hs:∀i, w'.entry A' i x*P i j=Z x (w'.loc i)*P i j:=by
    intro i
    by_cases hz:P i j=0
    · simp [hz]
    rw [actualOldPaddedWindowEntryInv432 w' A' i (hW' i) (hPad' i) x,
      actualOldPaddedWindowInverseOrient432 w A w' A' O P hO hO' i j (hPatch i j hz) (hPadR j)]
  have hsum:(∑i,Z x (w'.loc i)*P i j)=
      (Z*(actualOldPhysicalActiveEmbedding432 w'*P)) x j:=by
    simp only [Matrix.mul_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (w'.loc i)]
    · simp [actualOldPhysicalActiveEmbedding432]
    · intro y _ hy;simp [actualOldPhysicalActiveEmbedding432,hy]
    · simp
  simp only [Matrix.mul_apply,actualOldPhysicalFullColumnMatrix432]
  simp_rw [hs]
  rw [hsum,hE]
  have hZ:Z*(O*actualOldPhysicalActiveEmbedding432 w)=
      O*(actualOldPaddedWindowGram432 w A j)⁻¹*actualOldPhysicalActiveEmbedding432 w:=by
    dsimp [Z]
    calc
      _=O*(actualOldPaddedWindowGram432 w A j)⁻¹*(O.transpose*O)*
        actualOldPhysicalActiveEmbedding432 w:=by simp [Matrix.mul_assoc]
      _=_:=by rw [hO,Matrix.mul_one]
  rw [hZ]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [actualOldPhysicalActiveEmbedding432]
  rw [Finset.sum_eq_single (w.loc j)]
  · simp_rw [actualOldPaddedWindowEntryInv432 w A j (hW j) (hPad j)]
    simp
  · intro y _ hy;simp [hy]
  · simp

end
end Step17Source.Occupied.Marked