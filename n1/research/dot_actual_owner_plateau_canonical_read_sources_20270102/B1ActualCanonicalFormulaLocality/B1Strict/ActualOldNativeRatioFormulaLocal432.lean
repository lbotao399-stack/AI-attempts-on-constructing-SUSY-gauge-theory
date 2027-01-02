import ActualOldNativeRatioSparseGramCov432
/-! Formula-level (not numerical nonzero) locality of the genuine
own-window symmetric covariance and E=G C-I. With fixed original
window geometry, agreement of original full Gram entries on the
local ball pays the entire sum and all principal inverse reads;
no independent inverse branch or fitted nonzero support. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPrincipalGramSpectral851
open scoped Matrix BigOperators
noncomputable section
variable {G X:Type}[Fintype G][DecidableEq G][PseudoMetricSpace X]

theorem actualOldNativeRatioOwnColumnFormulaLocal432(A B:Matrix G G ℝ)
    (O:NativeWindowRoster G)(u:ℝ)(i j:G)(h:∀p∈O.patch i,∀q∈O.patch i,A p q=B p q):
    actualRtilde A O u j i=actualRtilde B O u j i:=by
  classical
  have hLocal:actualLocalGram A O u i=actualLocalGram B O u i:=by
    ext p q
    unfold actualLocalGram actualWindow
    simp only [Matrix.submatrix_apply,Matrix.add_apply,NativeWindowRoster.embed,Function.Embedding.coeFn_mk]
    rw [h p.val p.property q.val q.property]
  unfold actualRtilde
  by_cases hj:j∈O.patch i
  · simp only [dif_pos hj,hLocal]
  · simp only [dif_neg hj]

theorem actualOldNativeRatioCovFormulaLocal432(A B:Matrix G G ℝ)
    (O:NativeWindowRoster G)(i j:G)
    (hi:∀p∈O.patch i,∀q∈O.patch i,A p q=B p q)
    (hj:∀p∈O.patch j,∀q∈O.patch j,A p q=B p q):
    actualSymCovariance A O i j=actualSymCovariance B O i j:=by
  change (1/2:ℝ)*(actualRtilde A O 0 i j+actualRtilde A O 0 j i)=
    (1/2:ℝ)*(actualRtilde B O 0 i j+actualRtilde B O 0 j i)
  rw [actualOldNativeRatioOwnColumnFormulaLocal432 A B O 0 j i hj,
      actualOldNativeRatioOwnColumnFormulaLocal432 A B O 0 i j hi]

theorem actualOldNativeRatioCovFormulaExterior432(A:Matrix G G ℝ)
    (O:NativeWindowRoster G)(anchor:G→X)(S:ℝ)
    (hO:∀i j,j∈O.patch i→dist (anchor i) (anchor j)≤S)
    (i j:G)(h:S<dist (anchor i) (anchor j)):
    actualSymCovariance A O i j=0:=by
  have hi:i∉O.patch j:=by
    intro hh
    have h' := hO j i hh
    rw [dist_comm] at h'
    exact not_le_of_gt h h'
  have hj:j∉O.patch i:=fun hh=>not_le_of_gt h (hO i j hh)
  change (1/2:ℝ)*(actualRtilde A O 0 i j+actualRtilde A O 0 j i)=0
  rw [actualExteriorColumn A O 0 j i hi,actualExteriorColumn A O 0 i j hj,add_zero,mul_zero]

theorem actualOldNativeRatioEFormulaLocal432(A B:Matrix G G ℝ)
    (O:NativeWindowRoster G)(anchor:G→X)(S R:ℝ)(hS:0≤S)(hR:0≤R)
    (hO:∀i j,j∈O.patch i→dist (anchor i) (anchor j)≤S)
    (hA:∀i j,R<dist (anchor i) (anchor j)→A i j=0)
    (hB:∀i j,R<dist (anchor i) (anchor j)→B i j=0)
    (i j:G)
    (hEq:∀p q,dist (anchor j) (anchor p)≤R+2*S→dist (anchor j) (anchor q)≤R+2*S→A p q=B p q):
    (A*actualSymCovariance A O-1) i j=(B*actualSymCovariance B O-1) i j:=by
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hkj:S<dist (anchor k) (anchor j)
  · rw [actualOldNativeRatioCovFormulaExterior432 A O anchor S hO k j hkj,
        actualOldNativeRatioCovFormulaExterior432 B O anchor S hO k j hkj,mul_zero,mul_zero]
  · by_cases hik:R<dist (anchor i) (anchor k)
    · rw [hA i k hik,hB i k hik,zero_mul,zero_mul]
    · have hkj':dist (anchor j) (anchor k)≤S:=by rw [dist_comm];exact le_of_not_gt hkj
      have hij:dist (anchor j) (anchor i)≤R+2*S:=by
        have hh:=dist_triangle (anchor j) (anchor k) (anchor i)
        rw [dist_comm (anchor k) (anchor i)] at hh
        linarith [le_of_not_gt hik]
      have hkk:dist (anchor j) (anchor k)≤R+2*S:=by linarith
      rw [hEq i k hij hkk]
      congr 1
      apply actualOldNativeRatioCovFormulaLocal432
      · intro p hp q hq
        have hp' := (dist_triangle (anchor j) (anchor k) (anchor p)).trans
          (add_le_add hkj' (hO k p hp))
        have hq' := (dist_triangle (anchor j) (anchor k) (anchor q)).trans
          (add_le_add hkj' (hO k q hq))
        exact hEq p q (by linarith) (by linarith)
      · intro p hp q hq
        exact hEq p q (by linarith [hO j p hp]) (by linarith [hO j q hq])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOwnColumnFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioCovFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEFormulaLocal432
