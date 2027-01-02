import ActualOldNativeHeldRawFieldBorel432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01 MeasureTheory
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
/-- Exact literal original canonical held affine formula
AA.f + sum AA.L*actualHeldCoordinate, evaluated on same fixed
AA and original active window. No per-owner affine fit. -/
def actualOldNativeCanonicalAffineCurrentCore432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)(z:I→ℝ)(r:R):ℝ:=
  A.f r+∑q:Link n×Fin 3,A.L r q*actualHeldCoordinate w A g z q
theorem actualOldNativeCanonicalAffineCurrentCoreBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)(r:R):
    Measurable (fun z:I→ℝ=>actualOldNativeCanonicalAffineCurrentCore432 w A g z r):=by
  unfold actualOldNativeCanonicalAffineCurrentCore432
  exact measurable_const.add (Finset.measurable_fun_sum _ (fun q _=>measurable_const.mul
    (actualOldNativeHeldCoordinateBorel432 w A g q)))

theorem actualOldNativeCanonicalAffineMeanCoreBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(r:R):
    Measurable (fun _ : I→ℝ=>actualOldNativeCanonicalAffineCurrentCore432 w A 0 (fun _=>0) r):=measurable_const

theorem actualOldNativeCanonicalAffineCorePacketOrder432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)(z:I→ℝ)(r:R):
    actualOldNativeCanonicalAffineCurrentCore432 w A g z r=
      (∑q:Link n×Fin 3,A.L r q*actualHeldCoordinate w A g z q)+A.f r:=by
  unfold actualOldNativeCanonicalAffineCurrentCore432
  exact add_comm _ _
#print axioms actualOldNativeCanonicalAffineCurrentCoreBorel432
#print axioms actualOldNativeCanonicalAffineMeanCoreBorel432
#print axioms actualOldNativeCanonicalAffineCorePacketOrder432
end
end Step17Source.Occupied.Marked
