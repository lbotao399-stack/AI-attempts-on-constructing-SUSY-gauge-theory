import ActualOldNativeRatioFormulaLocal432
/-! Shifted original own-window defect uses the literal same principal
inverse on A+uI for every u. All A-local entries, not merely evaluated
nonzero factors, determine the original shifted determinant source. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
noncomputable section
variable {G X:Type}[Fintype G][DecidableEq G][PseudoMetricSpace X]
theorem actualOldNativeDetShiftDefectFormulaLocal432(A B:Matrix G G ℝ)(O:NativeWindowRoster G)
    (anchor:G→X)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (hO:∀i j,j∈O.patch i→dist (anchor i) (anchor j)≤S)
    (hA:∀i j,R<dist (anchor i) (anchor j)→A i j=0)
    (hB:∀i j,R<dist (anchor i) (anchor j)→B i j=0)
    (u:ℝ)(i j:G)(hEq:∀p q,dist (anchor j) (anchor p)≤R+S→dist (anchor j) (anchor q)≤R+S→A p q=B p q):
    actualDefect A O u i j=actualDefect B O u i j:=by
  unfold actualDefect
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk:k∈O.patch j
  · by_cases hik:R<dist (anchor i) (anchor k)
    · have hne:i≠k:=by intro he;subst k;simp at hik;linarith
      simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,hA i k hik,hB i k hik]
    · have hi:dist (anchor j) (anchor i)≤R+S:=by
        have hh:=dist_triangle (anchor j) (anchor k) (anchor i)
        rw [dist_comm (anchor k) (anchor i)] at hh
        linarith [hO j k hk,le_of_not_gt hik]
      have hkk:dist (anchor j) (anchor k)≤R+S:=by linarith [hO j k hk]
      rw [Matrix.add_apply,Matrix.add_apply,hEq i k hi hkk]
      rw [actualOldNativeRatioOwnColumnFormulaLocal432 A B O u j k (fun p hp q hq=>hEq p q (by linarith [hO j p hp]) (by linarith [hO j q hq]))]
  · rw [actualExteriorColumn A O u j k hk,actualExteriorColumn B O u j k hk,mul_zero,mul_zero]
theorem actualOldNativeDetShiftDefectExterior432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (anchor:G→X)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (hO:∀i j,j∈O.patch i→dist (anchor i) (anchor j)≤S)
    (hA:∀i j,R<dist (anchor i) (anchor j)→A i j=0)
    (u:ℝ)(i j:G)(hfar:R+S<dist (anchor i) (anchor j)):
    actualDefect A O u i j=0:=by
  unfold actualDefect
  rw [Matrix.sub_apply,Matrix.mul_apply]
  have hij:i≠j:=by intro h;subst j;simp at hfar;linarith
  rw [Matrix.one_apply_ne hij,sub_zero]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk:k∈O.patch j
  · have hik:R<dist (anchor i) (anchor k):=by
      have ht:=dist_triangle (anchor i) (anchor k) (anchor j)
      rw [dist_comm (anchor k) (anchor j)] at ht
      linarith [hO j k hk]
    have hne:i≠k:=by intro h;subst k;simp at hik;linarith
    simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,hA i k hik]
  · rw [actualExteriorColumn A O u j k hk,mul_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetShiftDefectFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetShiftDefectExterior432
