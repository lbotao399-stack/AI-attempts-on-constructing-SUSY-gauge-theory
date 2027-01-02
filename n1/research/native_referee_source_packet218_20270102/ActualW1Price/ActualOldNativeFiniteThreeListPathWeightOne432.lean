import ActualOldNativeFirstPhysicalFixedObserver432
namespace OriginalActualCompletePathMatrix948
open OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
noncomputable section
variable {l m n:Type}
def PathWeightOne432(A:PathMatrix m n):Prop:=∀i j p,1≤A.weight i j p
theorem pathWeightOneZero432:PathWeightOne432 (zeroPath:PathMatrix m n):=by intro i j p; exact PEmpty.elim p
theorem pathWeightOneUnit432[DecidableEq n]:PathWeightOne432 (unitPath:PathMatrix n n):=by intro i j p; rfl
theorem pathWeightOneMul432 [Fintype m] (A:PathMatrix l m)(B:PathMatrix m n)
    (hA:PathWeightOne432 A)(hB:PathWeightOne432 B):PathWeightOne432 (mulPath A B):=by
  intro i j p
  exact one_le_mul_of_one_le_of_one_le (hA i p.1 p.2.1) (hB p.1 j p.2.2)
theorem pathWeightOneAdd432(A B:PathMatrix m n)(hA:PathWeightOne432 A)(hB:PathWeightOne432 B):
    PathWeightOne432 (addPath A B):=by
  intro i j p
  cases p with
  | inl p => exact hA i j p
  | inr p => exact hB i j p
theorem pathWeightOneTranspose432(A:PathMatrix m n)(hA:PathWeightOne432 A):PathWeightOne432 (transposePath A):=
  fun j i p=>hA i j p
theorem pathWeightOneAdj432(A:PathMatrix m n)(hA:PathWeightOne432 A):PathWeightOne432 (adjPath A):=
  fun j i p=>hA i j p
theorem pathWeightOneScale432(z:ℂ)(A:PathMatrix m n)(hA:PathWeightOne432 A):PathWeightOne432 (scalePath z A):=hA
theorem pathWeightOneCol432(A:PathMatrix l m)(B:PathMatrix l n)(hA:PathWeightOne432 A)(hB:PathWeightOne432 B):
    PathWeightOne432 (colPath A B):=by
  intro i j p
  cases j with
  | inl j=>exact hA i j p
  | inr j=>exact hB i j p
theorem pathWeightOneRow432(A:PathMatrix m l)(B:PathMatrix n l)(hA:PathWeightOne432 A)(hB:PathWeightOne432 B):
    PathWeightOne432 (rowPath A B):=pathWeightOneTranspose432 _ (pathWeightOneCol432 _ _
      (pathWeightOneTranspose432 _ hA) (pathWeightOneTranspose432 _ hB))
theorem pathWeightOneContinued432(side:n→OriginalOffcapInheritedThreeListPair948.ActualList)
    (A:PathMatrix n n)(hA:PathWeightOne432 A):PathWeightOne432 (continuedPath side A):=by
  intro i j
  change ∀p:(chooseSource side A i j).Path i j,1≤(chooseSource side A i j).weight i j p
  by_cases h:side i=side j
  · rw [chooseSource,if_pos h]
    exact pathWeightOneAdd432 _ _ (pathWeightOneScale432 _ _ hA)
      (pathWeightOneScale432 _ _ (pathWeightOneTranspose432 _ hA)) i j
  · rw [chooseSource,if_neg h]
    exact hA i j
variable {f c:Type}[Fintype f][Fintype c][DecidableEq f]
theorem pathWeightOneCreation432(Pplus J Pc:PathMatrix f f)
    (hplus:PathWeightOne432 Pplus)(hJ:PathWeightOne432 J)(hPc:PathWeightOne432 Pc):
    PathWeightOne432 (actualCreationPath Pplus J Pc):=by
  unfold actualCreationPath
  repeat first | apply pathWeightOneCol432 | apply pathWeightOneTranspose432 |
    apply pathWeightOneMul432 | apply pathWeightOneZero432 |
    apply pathWeightOneUnit432 | assumption
theorem pathWeightOneRemoval432(Pminus P:PathMatrix f f)
    (hminus:PathWeightOne432 Pminus)(hP:PathWeightOne432 P):
    PathWeightOne432 (actualRemovalPath Pminus P):=by
  unfold actualRemovalPath
  repeat first | apply pathWeightOneRow432 | apply pathWeightOneAdj432 |
    apply pathWeightOneZero432 | apply pathWeightOneUnit432 | assumption
theorem pathWeightOneActualOpen432(Pplus J Pc Pminus P:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c)
    (hplus:PathWeightOne432 Pplus)(hJ:PathWeightOne432 J)(hPc:PathWeightOne432 Pc)
    (hminus:PathWeightOne432 Pminus)(hP:PathWeightOne432 P)
    (hEp:PathWeightOne432 Ep)(hEh:PathWeightOne432 Eh):
    PathWeightOne432 (actualOpenPath Pplus J Pc Pminus P Ep Eh):=by
  exact pathWeightOneCol432 _ _ (pathWeightOneTranspose432 _ (pathWeightOneMul432 _ _ hEp
    (pathWeightOneCreation432 Pplus J Pc hplus hJ hPc)))
    (pathWeightOneMul432 _ _ (pathWeightOneRemoval432 Pminus P hminus hP) hEh)
theorem pathWeightOneActualPair432(Pplus J Pc Pminus P M Mc:PathMatrix f f)
    (hplus:PathWeightOne432 Pplus)(hJ:PathWeightOne432 J)(hPc:PathWeightOne432 Pc)
    (hminus:PathWeightOne432 Pminus)(hP:PathWeightOne432 P)
    (hM:PathWeightOne432 M)(hMc:PathWeightOne432 Mc):
    PathWeightOne432 (actualContinuedPairPath Pplus J Pc Pminus P M Mc):=by
  let hX:=pathWeightOneCreation432 Pplus J Pc hplus hJ hPc
  let hY:=pathWeightOneRemoval432 Pminus P hminus hP
  apply pathWeightOneContinued432
  exact pathWeightOneAdd432 _ _ (pathWeightOneTranspose432 _ (pathWeightOneMul432 _ _
    (pathWeightOneMul432 _ _ hY hM) hX))
    (pathWeightOneMul432 _ _ (pathWeightOneMul432 _ _ hY hMc) hX)
#print axioms pathWeightOneActualOpen432
#print axioms pathWeightOneActualPair432
end
end OriginalActualCompletePathMatrix948
