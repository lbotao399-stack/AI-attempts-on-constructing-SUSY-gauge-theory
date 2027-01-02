import ActualOldNativeRatioFormulaLocal432
/-! Literal complete original selected row formula -> Gram -> same
own symmetric covariance -> ratio E locality. Not an evaluated
nonzero support theorem: the full row potential supplies zeros in
both matrices, and all possible retained row entries are read. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {I G R X:Type}[Fintype G][DecidableEq G][Fintype R][PseudoMetricSpace X]

theorem actualOldNativeRatioGramFromRawRowLocal432(w:Windows I G)(A A':Rows G R)
    (anchorR:R→X)(anchorG:G→X)(B D:ℝ)(hB:0≤B)
    (hA:∀a p,B<dist (anchorR a) (anchorG p)→A.L a p=0)
    (hA':∀a p,B<dist (anchorR a) (anchorG p)→A'.L a p=0)
    (j p q:G)(hp:dist (anchorG j) (anchorG p)≤D)(hq:dist (anchorG j) (anchorG q)≤D)
    (hEq:∀a p,dist (anchorG j) (anchorR a)≤D+B→dist (anchorG j) (anchorG p)≤D→A.L a p=A'.L a p):
    fullSelectedGram w A p q=fullSelectedGram w A' p q:=by
  classical
  unfold fullSelectedGram
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases h: B<dist (anchorR a) (anchorG p)
  · have h1:w.coeff A a p=0:=by simp [Windows.coeff,hA a p h]
    have h2:w.coeff A' a p=0:=by simp [Windows.coeff,hA' a p h]
    rw [h1,h2,zero_mul,zero_mul]
  · have ha:dist (anchorG j) (anchorR a)≤D+B:=by
      have hh:=dist_triangle (anchorG j) (anchorG p) (anchorR a)
      rw [dist_comm (anchorG p) (anchorR a)] at hh
      linarith [le_of_not_gt h]
    unfold Windows.coeff
    rw [hEq a p ha hp,hEq a q ha hq]

theorem actualOldNativeRatioEFromRawRowLocal432(w:Windows I G)(A A':Rows G R)
    (O:NativeWindowRoster G)(anchorR:R→X)(anchorG:G→X)(B S:ℝ)(hB:0≤B)(hS:0≤S)
    (hO:∀i j,j∈O.patch i→dist (anchorG i) (anchorG j)≤S)
    (hA:∀a p,B<dist (anchorR a) (anchorG p)→A.L a p=0)
    (hA':∀a p,B<dist (anchorR a) (anchorG p)→A'.L a p=0)
    (i j:G)
    (hEq:∀a p,dist (anchorG j) (anchorR a)≤3*B+2*S→
      dist (anchorG j) (anchorG p)≤2*B+2*S→A.L a p=A'.L a p):
    (fullSelectedGram w A*actualSymCovariance (fullSelectedGram w A) O-1) i j=
      (fullSelectedGram w A'*actualSymCovariance (fullSelectedGram w A') O-1) i j:=by
  apply actualOldNativeRatioEFormulaLocal432 (fullSelectedGram w A) (fullSelectedGram w A') O anchorG S (2*B)
    hS (by positivity) hO
    (actualOldNativeFullGramSparse432 w A anchorR anchorG B hB hA)
    (actualOldNativeFullGramSparse432 w A' anchorR anchorG B hB hA')
  intro p q hp hq
  apply actualOldNativeRatioGramFromRawRowLocal432 w A A' anchorR anchorG B (2*B+2*S) hB hA hA' j p q hp hq
  intro a x ha hx
  exact hEq a x (by linarith) hx
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioGramFromRawRowLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEFromRawRowLocal432
