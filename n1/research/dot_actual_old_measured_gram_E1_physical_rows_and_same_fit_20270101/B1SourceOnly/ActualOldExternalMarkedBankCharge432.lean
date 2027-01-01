import ActualOldCanonicalExteriorCharge432
import ActualOldExternalEvenBankCommutativity432

/-! Actual external marked subset bank conserves total Z/4 charge.
The original numerical Koszul sign is scalar; charge sums on
true disjoint subset union, not on arbitrary multiplicities. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)
local notation "Bank"=>Finset E→Ext

def actualOldMarkedBankGrade432 (q:E→ZMod 4)(ch:O→ZMod 4)(F:Bank):Prop:=
  ∀I:Finset E,actualOldExteriorCharge432 ch (∑i∈I,q i) (F I)

theorem actualOldMarkedBankProductGrade432 (odd:E→Bool)(q:E→ZMod 4)(ch:O→ZMod 4)
    (F G:Bank)(hF:actualOldMarkedBankGrade432 q ch F)(hG:actualOldMarkedBankGrade432 q ch G):
    actualOldMarkedBankGrade432 q ch (actualEvaluatedExternalProduct odd F G):=by
  classical
  intro S
  unfold actualEvaluatedExternalProduct
  apply actualOldExteriorChargeSum432
  intro I
  apply actualOldExteriorChargeSum432
  intro J
  by_cases h:Disjoint I J∧I∪J=S
  · rw [if_pos h,←h.2,Finset.sum_union h.1]
    exact actualOldExteriorChargeSmul432 ch _ _ _
      (actualOldExteriorChargeMul432 ch _ _ _ _ (hF I) (hG J))
  · rw [if_neg h]
    exact actualOldExteriorChargeZero432 ch _

theorem actualOldMarkedBankSumGrade432 {K:Type}[Fintype K] (q:E→ZMod 4)(ch:O→ZMod 4)
    (F:K→Bank)(hF:∀k,actualOldMarkedBankGrade432 q ch (F k)):
    actualOldMarkedBankGrade432 q ch (fun I:Finset E=>∑k,F k I):=by
  intro I
  apply actualOldExteriorChargeSum432
  exact fun k=>hF k I

theorem actualOldMarkedBankScalarGrade432 (q:E→ZMod 4)(ch:O→ZMod 4)
    (F:Bank)(hF:actualOldMarkedBankGrade432 q ch F)(c:Finset E→ℂ):
    actualOldMarkedBankGrade432 q ch (fun I=>c I • F I):=
  fun I=>actualOldExteriorChargeSmul432 ch _ _ _ (hF I)

end
end Step17Source.Occupied.HardTwo
