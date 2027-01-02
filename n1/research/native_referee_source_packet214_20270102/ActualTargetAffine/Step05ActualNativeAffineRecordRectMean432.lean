import Step05ActualNativeAffineRectMean432
import ActualProtectedRecordRootedLinearCore432

/-! Actual protected record's finite uniform member roster, when it is
the original centered rectangle registration. Exact enumerated
reindexing, not an independent fitted mean or a sample approximation. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualAffineProtectedRectMean432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (P:ℕ)(e:I≃(Fin 4→Fin (2*P+1)))
    (hLift:∀q j,D.lift q j=((e q j).val:ℤ)-(P:ℤ))(j:Fin 4):
    (∑q:I,(D.lift q j:ℝ))=0:=by
  have h:(∑q:I,D.lift q j)=0:=by
    simp_rw [hLift]
    exact (Equiv.sum_comp e (fun z:Fin 4→Fin (2*P+1)=>((z j).val:ℤ)-(P:ℤ))).trans
      (actualAffinePatchOffsetMean432 P j)
  exact_mod_cast h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffineProtectedRectMean432
