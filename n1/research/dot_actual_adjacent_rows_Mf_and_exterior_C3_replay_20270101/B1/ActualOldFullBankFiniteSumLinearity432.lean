import ActualChronologicalConnectedFullBank432

/-! Literal original marked exterior product is bilinear in its
two banks. Unchanged exact sign, disjoint marks and ordered
fermionic multiplication. This is the finite linearity needed
to compress complete local ratio sublabels through each actual
connected tuple; it is not independent component expectation.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {ExtLabel Out:Type}[LinearOrder ExtLabel][Fintype ExtLabel]
  [LinearOrder Out][Fintype Out]
local notation "Bank"=>ExternalBank (ExtLabel:=ExtLabel)(Out:=Out)
local notation "Ext"=>CoeffExt (Out:=Out)
variable (odd:ExtLabel→Bool)

theorem actualOldFullExternalProductSumLeft432 {T:Type}[Fintype T]
    (A:T→Bank)(B:Bank)(I:Finset ExtLabel):
    actualEvaluatedExternalProduct odd (fun x=>∑t,A t x) B I=
      ∑t,actualEvaluatedExternalProduct odd (A t) B I:=by
  classical
  unfold actualEvaluatedExternalProduct
  have h:∀X Y:Finset ExtLabel,
      (if Disjoint X Y ∧ X∪Y=I then
        actualExternalProductSign odd X Y • ((∑t,A t X)*B Y) else 0)=
      ∑t:T,if Disjoint X Y ∧ X∪Y=I then
        actualExternalProductSign odd X Y • (A t X*B Y) else 0:=by
    intro X Y
    by_cases he:Disjoint X Y ∧ X∪Y=I
    · simp [he,Finset.sum_mul,Finset.smul_sum]
    · simp [he]
  simp_rw [h]
  calc
    _=∑X:Finset ExtLabel,∑t:T,∑Y:Finset ExtLabel,
      if Disjoint X Y ∧ X∪Y=I then actualExternalProductSign odd X Y • (A t X*B Y) else 0:=by
        apply Finset.sum_congr rfl
        intro X _
        exact Finset.sum_comm
    _=_:=Finset.sum_comm

theorem actualOldFullExternalProductSumRight432 {T:Type}[Fintype T]
    (A:Bank)(B:T→Bank)(I:Finset ExtLabel):
    actualEvaluatedExternalProduct odd A (fun y=>∑t,B t y) I=
      ∑t,actualEvaluatedExternalProduct odd A (B t) I:=by
  classical
  unfold actualEvaluatedExternalProduct
  have h:∀X Y:Finset ExtLabel,
      (if Disjoint X Y ∧ X∪Y=I then
        actualExternalProductSign odd X Y • (A X*(∑t,B t Y)) else 0)=
      ∑t:T,if Disjoint X Y ∧ X∪Y=I then
        actualExternalProductSign odd X Y • (A X*B t Y) else 0:=by
    intro X Y
    by_cases he:Disjoint X Y ∧ X∪Y=I
    · simp [he,Finset.mul_sum,Finset.smul_sum]
    · simp [he]
  simp_rw [h]
  calc
    _=∑X:Finset ExtLabel,∑t:T,∑Y:Finset ExtLabel,
      if Disjoint X Y ∧ X∪Y=I then actualExternalProductSign odd X Y • (A X*B t Y) else 0:=by
        apply Finset.sum_congr rfl
        intro X _
        exact Finset.sum_comm
    _=_:=Finset.sum_comm

end
end Step17Source.Occupied.Marked
