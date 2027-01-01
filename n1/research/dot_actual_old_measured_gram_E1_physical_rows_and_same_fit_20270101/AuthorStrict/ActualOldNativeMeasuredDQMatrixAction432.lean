import ActualOldNativeRootedLinearMap432
import ActualOldDirectReferenceDQCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
/-- Flat original unit stored-color DQ rows, not an abstract matrix.
Once the actual differentiated unit action is supplied, arbitrary
cochain action is exact by the original rootedBond linear map. -/
theorem actualOldNativeMeasuredDQMatrixAction432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualOldDirectCol432 N→ℝ)(c:Fin 3)
    (hMeasured:∀q:ActualOldDirectCol432 N,
      actualOldDirectReferenceDQValue432 N (fun _=>1) D c q=
        actualFirstRecordRootedBondLinear432 D (fun e=>actualOldDirectFrameInput432 N q (e,c))):
    (∑q:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1) D c q*A q)=
      actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c)):=by
  let Lmap:=actualOldNativeRecordLinearMap432 D
  let u:=fun q:ActualOldDirectCol432 N=>(fun e=>actualOldDirectFrameInput432 N q (e,c))
  have hu:(∑q:ActualOldDirectCol432 N,A q • u q)=(fun e=>A (e,c)):=by
    funext e
    simp [u,Finset.sum_apply,Pi.smul_apply,actualOldDirectFrameInput432,smul_eq_mul,mul_ite]
  calc
    _=∑q:ActualOldDirectCol432 N,Lmap (u q)*A q:=by
      apply Finset.sum_congr rfl
      intro q _
      rw [hMeasured q]
      exact congrArg (fun a:ℝ=>a*A q) (actualOldNativeRecordLinearMapRead432 D (u q)).symm
    _=Lmap (∑q:ActualOldDirectCol432 N,A q • u q):=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [map_smul,smul_eq_mul,mul_comm]
    _=_:=by rw [hu];exact actualOldNativeRecordLinearMapRead432 D _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMeasuredDQMatrixAction432
