import ActualOldNativeRatioEFromRawRowLocal432
import ActualOldNativeRatioOccurrenceCore432
/-! Exact formula-level original affine source, own-window mean
and linear residual locality, on the same actual selected geometry.
Neither independent mean nor full global inverse is introduced. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open scoped Matrix BigOperators
noncomputable section
variable {I G R X:Type}[Fintype G][DecidableEq G][Fintype R][PseudoMetricSpace X]

theorem actualOldNativeRatioSelectedSourceFormulaLocal432(w:Windows I G)(A A':Rows G R)
    (anchorR:R→X)(anchorG:G→X)(B D:ℝ)(hB:0≤B)
    (hA:∀a p,B<dist (anchorR a) (anchorG p)→A.L a p=0)
    (hA':∀a p,B<dist (anchorR a) (anchorG p)→A'.L a p=0)
    (j p:G)(hp:dist (anchorG j) (anchorG p)≤D)
    (hL:∀a p,dist (anchorG j) (anchorR a)≤D+B→dist (anchorG j) (anchorG p)≤D→A.L a p=A'.L a p)
    (hf:∀a,dist (anchorG j) (anchorR a)≤D+B→A.f a=A'.f a):
    fullSelectedSource w A p=fullSelectedSource w A' p:=by
  unfold fullSelectedSource
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:B<dist (anchorR a) (anchorG p)
  · have h1:w.coeff A a p=0:=by simp [Windows.coeff,hA a p h]
    have h2:w.coeff A' a p=0:=by simp [Windows.coeff,hA' a p h]
    rw [h1,h2,zero_mul,zero_mul]
  · have ha:dist (anchorG j) (anchorR a)≤D+B:=by
      have hh:=dist_triangle (anchorG j) (anchorG p) (anchorR a)
      rw [dist_comm (anchorG p) (anchorR a)] at hh
      linarith [le_of_not_gt h]
    unfold Windows.coeff
    rw [hL a p ha hp,hf a ha]

theorem actualOldNativeRatioMeanFormulaLocal432(A B:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j j':G→ℝ)(i:G)
    (hG:∀p∈O.patch i,∀q∈O.patch i,A p q=B p q)
    (hj:∀p∈O.patch i,j p=j' p):
    actualFullMean A O j i=actualFullMean B O j' i:=by
  unfold actualFullMean Matrix.mulVec dotProduct
  simp only [Matrix.neg_apply,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp:p∈O.patch i
  · rw [actualOldNativeRatioOwnColumnFormulaLocal432 A B O 0 i p hG,hj p hp]
  · rw [actualExteriorColumn A O 0 i p hp,actualExteriorColumn B O 0 i p hp,neg_zero,zero_mul,zero_mul]

theorem actualOldNativeRatioLinearFormulaLocal432(A B:Matrix G G ℝ)(O:NativeWindowRoster G)
    (anchor:G→X)(S R0:ℝ)(hS:0≤S)(hR:0≤R0)
    (hO:∀i j,j∈O.patch i→dist (anchor i) (anchor j)≤S)
    (hA:∀i j,R0<dist (anchor i) (anchor j)→A i j=0)
    (hB:∀i j,R0<dist (anchor i) (anchor j)→B i j=0)
    (j j':G→ℝ)(i:G)
    (hG:∀p q,dist (anchor i) (anchor p)≤R0+S→dist (anchor i) (anchor q)≤R0+S→A p q=B p q)
    (hj:∀p,dist (anchor i) (anchor p)≤R0+S→j p=j' p):
    (A*ᵥactualFullMean A O j+j) i=(B*ᵥactualFullMean B O j'+j') i:=by
  change (A*ᵥactualFullMean A O j) i+j i=(B*ᵥactualFullMean B O j') i+j' i
  have hii:dist (anchor i) (anchor i)≤R0+S:=by rw [dist_self];linarith
  rw [hj i hii]
  congr 1
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro k _
  change A i k*actualFullMean A O j k=B i k*actualFullMean B O j' k
  by_cases hk:R0<dist (anchor i) (anchor k)
  · rw [hA i k hk,hB i k hk,zero_mul,zero_mul]
  · have hik:=le_of_not_gt hk
    have hkk:dist (anchor i) (anchor k)≤R0+S:=by linarith
    rw [hG i k hii hkk]
    congr 1
    apply actualOldNativeRatioMeanFormulaLocal432
    · intro p hp q hq
      exact hG p q ((dist_triangle _ (anchor k) _).trans (add_le_add hik (hO k p hp)))
        ((dist_triangle _ (anchor k) _).trans (add_le_add hik (hO k q hq)))
    · intro p hp
      exact hj p ((dist_triangle _ (anchor k) _).trans (add_le_add hik (hO k p hp)))

theorem actualOldNativeRatioLinearFromRawRowLocal432(w:Windows I G)(A A':Rows G R)
    (O:NativeWindowRoster G)(anchorR:R→X)(anchorG:G→X)(B S:ℝ)(hB:0≤B)(hS:0≤S)
    (hO:∀i j,j∈O.patch i→dist (anchorG i) (anchorG j)≤S)
    (hA:∀a p,B<dist (anchorR a) (anchorG p)→A.L a p=0)
    (hA':∀a p,B<dist (anchorR a) (anchorG p)→A'.L a p=0)
    (i:G)
    (hL:∀a p,dist (anchorG i) (anchorR a)≤3*B+S→dist (anchorG i) (anchorG p)≤2*B+S→A.L a p=A'.L a p)
    (hf:∀a,dist (anchorG i) (anchorR a)≤3*B+S→A.f a=A'.f a):
    (fullSelectedGram w A*ᵥactualFullMean (fullSelectedGram w A) O (fullSelectedSource w A)+fullSelectedSource w A) i=
      (fullSelectedGram w A'*ᵥactualFullMean (fullSelectedGram w A') O (fullSelectedSource w A')+fullSelectedSource w A') i:=by
  apply actualOldNativeRatioLinearFormulaLocal432 (fullSelectedGram w A) (fullSelectedGram w A') O anchorG S (2*B)
    hS (by positivity) hO
    (actualOldNativeFullGramSparse432 w A anchorR anchorG B hB hA)
    (actualOldNativeFullGramSparse432 w A' anchorR anchorG B hB hA')
  · intro p q hp hq
    apply actualOldNativeRatioGramFromRawRowLocal432 w A A' anchorR anchorG B (2*B+S) hB hA hA' i p q hp hq
    intro a x ha hx
    exact hL a x (by linarith) hx
  · intro p hp
    apply actualOldNativeRatioSelectedSourceFormulaLocal432 w A A' anchorR anchorG B (2*B+S) hB hA hA' i p hp
    · intro a x ha hx;exact hL a x (by linarith) hx
    · intro a ha;exact hf a (by linarith)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioSelectedSourceFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMeanFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearFromRawRowLocal432
