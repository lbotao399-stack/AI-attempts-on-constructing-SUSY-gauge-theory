import ActualOldNativeDetWordFormulaLocal432
import ActualOldNativeRatioEFromRawRowLocal432
/-! Original full determinant label formula, using the same actual selected
Gram rows and both true own-window/covariance shifted reads. For every
literal read vertex all geometrically possible original row entries are
supplied; no evaluated support callback or independent inverse. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
noncomputable section
variable {E I R X:Type}[Fintype E][DecidableEq E][Fintype R][PseudoMetricSpace X]
local notation "Col"=>E×Fin 3
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 E
theorem actualOldNativeDetSelectedLabelFormulaLocal432(w:Windows I Col)(A A':Rows Col R)
    (Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)(anchorR:R→X)(anchorG:Col→X)(B S:ℝ)
    (hB:0≤B)(hS:0≤S)(hO:∀i j,j∈O.patch i→dist (anchorG i) (anchorG j)≤S)
    (hA:∀a p,B<dist (anchorR a) (anchorG p)→A.L a p=0)
    (hA':∀a p,B<dist (anchorR a) (anchorG p)→A'.L a p=0)(l:Label)
    (hEq:∀z∈actualFirstPhysicalDeterminantReads432 l,∀rr p,dist (anchorG z) (anchorR rr)≤3*B+2*S→dist (anchorG z) (anchorG p)≤2*B+2*S→A.L rr p=A'.L rr p):
    actualFirstPhysicalDeterminantNegativeLog432 (fullSelectedGram w A) Aflat O Oflat l=
      actualFirstPhysicalDeterminantNegativeLog432 (fullSelectedGram w A') Aflat O Oflat l:=by
  let G:=fullSelectedGram w A
  let G':=fullSelectedGram w A'
  have hGram(z:Col)(hz:z∈actualFirstPhysicalDeterminantReads432 l)(p q:Col)
      (hp:dist (anchorG z) (anchorG p)≤2*B+2*S)(hq:dist (anchorG z) (anchorG q)≤2*B+2*S):G p q=G' p q:=by
    apply actualOldNativeRatioGramFromRawRowLocal432 w A A' anchorR anchorG B (2*B+2*S) hB hA hA' z p q hp hq
    intro rr a hr ha
    exact hEq z hz rr a (by linarith) ha
  have hR(j:Col)(hj:j∈actualFirstPhysicalDeterminantReads432 l)(i:Col)(u:ℝ):actualRtilde G O u i j=actualRtilde G' O u i j:=by
    apply actualOldNativeRatioOwnColumnFormulaLocal432 G G' O u j i
    intro p hp q hq
    exact hGram j hj p q (by linarith [hO j p hp]) (by linarith [hO j q hq])
  have hE(j:Col)(hj:j∈actualFirstPhysicalDeterminantReads432 l)(i:Col)(u:ℝ):actualDefect G O u i j=actualDefect G' O u i j:=by
    apply actualOldNativeDetShiftDefectFormulaLocal432 G G' O anchorG (2*B) S (by positivity) hS hO
      (actualOldNativeFullGramSparse432 w A anchorR anchorG B hB hA)
      (actualOldNativeFullGramSparse432 w A' anchorR anchorG B hB hA') u i j
    intro p q hp hq
    exact hGram j hj p q (by linarith) (by linarith)
  have hC(j:Col)(hj:j∈actualFirstPhysicalDeterminantReads432 l)(i:Col):
      (G*actualSymCovariance G O-1) i j=(G'*actualSymCovariance G' O-1) i j:=
    actualOldNativeRatioEFromRawRowLocal432 w A A' O anchorR anchorG B S hB hS hO hA hA' i j (hEq j hj)
  change actualFirstPhysicalDeterminantNegativeLog432 G Aflat O Oflat l=actualFirstPhysicalDeterminantNegativeLog432 G' Aflat O Oflat l
  cases l with
  | localPair e=>
    unfold actualFirstPhysicalDeterminantNegativeLog432
    apply Finset.sum_congr rfl
    intro c _
    have hj:(e,c)∈actualFirstPhysicalDeterminantReads432 (.localPair e):=by
      change (e,c)∈List.ofFn (fun c:Fin 3=>(e,c))
      rw [List.mem_ofFn'];exact ⟨c,rfl⟩
    unfold actualFirstWindowPairedLocalLog432
    simp_rw [hR (e,c) hj (e,c)]
  | windowTail ref i x k p=>
    cases ref
    · apply actualOldNativeDetWindowLabelFormulaLocal432 G G' Aflat O Oflat i x k p
      · intro u;exact hR x (by simp [actualFirstPhysicalDeterminantReads432,actualFirstDeterminantRead432]) i u
      · intro u z hz q hq;exact hE q hq z u
    · exact actualOldNativeDetWindowReferenceConstant432 G G' Aflat O Oflat i x k p
  | covarianceTail i k p=>
    apply actualOldNativeDetCovLabelFormulaLocal432 G G' Aflat O Oflat i k p
    intro z hz q hq
    exact hC q hq z
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetSelectedLabelFormulaLocal432
