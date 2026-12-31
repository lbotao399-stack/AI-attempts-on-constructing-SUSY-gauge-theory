import ActualFirstWindowDeterminantNumericalRole432
import OriginalActualRowColQuadratic851

/-! Exact positive ordered determinant-tail price, on the same
literal author first Rtilde E^n word and root. No trace cycling
or dropping repeated coordinates. Integration in quantitative
resolvent source separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
open scoped BigOperators
variable {G:Type}[Fintype G][DecidableEq G]

def actualAbsMatrix432 (A:Matrix G G ℝ):Matrix G G ℝ:=fun i j=>|A i j|

theorem actualWindowOrderedWord_abs432
    (T:Matrix G G ℝ)(i j:G)(n:ℕ)(w:Fin n→G):
    |actualWindowOrderedWord432 T i j n w|=
      actualWindowOrderedWord432 (actualAbsMatrix432 T) i j n w:=by
  induction n generalizing i j with
  | zero=>rfl
  | succ n ih=>
    simp [actualWindowOrderedWord432,actualAbsMatrix432,abs_mul,ih]

theorem actualFirstWindowResolventWordAbs_sum432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i:G)(k:ℕ):
    (∑x:G,∑w:Fin k→G,|actualFirstWindowResolventWord432 A O u i x k w|)=
      (actualAbsMatrix432 (actualRtilde A O u)*
        (actualAbsMatrix432 (actualDefect A O u))^(k+1)) i i:=by
  unfold actualFirstWindowResolventWord432
  simp_rw [abs_mul,actualWindowOrderedWord_abs432,←Finset.mul_sum,actualWindowOrderedWord_sum432]
  rw [Matrix.mul_apply]
  rfl

theorem actualAbsMatrixRowCap432 (T:Matrix G G ℝ)(B:ℝ)(h:rowCap T B):
    rowCap (actualAbsMatrix432 T) B:=by
  intro i
  simpa [rowCap,actualAbsMatrix432] using h i

theorem actualAbsMatrixPowRowCap432 (T:Matrix G G ℝ)(B:ℝ)(hB:0≤B)(h:rowCap T B)
    (n:ℕ):rowCap ((actualAbsMatrix432 T)^n) (B^n):=by
  induction n with
  | zero=>intro i; simp [rowCap,Matrix.one_apply]
  | succ n ih=>
    rw [pow_succ,pow_succ]
    exact actualAbsRowMul _ _ _ _ (pow_nonneg hB _) hB ih (actualAbsMatrixRowCap432 T B h)

theorem actualFirstWindowResolventWordAbs_price432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i:G)(k:ℕ)
    (Rcap Ecap:ℝ)(hR:0≤Rcap)(hE:0≤Ecap)
    (hr:rowCap (actualRtilde A O u) Rcap)
    (he:rowCap (actualDefect A O u) Ecap):
    (∑x:G,∑w:Fin k→G,|actualFirstWindowResolventWord432 A O u i x k w|)≤
      Rcap*Ecap^(k+1):=by
  rw [actualFirstWindowResolventWordAbs_sum432]
  let M:=actualAbsMatrix432 (actualRtilde A O u)*
    (actualAbsMatrix432 (actualDefect A O u))^(k+1)
  have hM:rowCap M (Rcap*Ecap^(k+1)):=actualAbsRowMul _ _ _ _ hR
    (pow_nonneg hE _) (actualAbsMatrixRowCap432 _ _ hr)
    (actualAbsMatrixPowRowCap432 _ _ hE he _)
  exact (le_abs_self (M i i)).trans
    ((Finset.single_le_sum (fun j _=>abs_nonneg (M i j)) (Finset.mem_univ i)).trans (hM i))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstWindowResolventWordAbs_price432
