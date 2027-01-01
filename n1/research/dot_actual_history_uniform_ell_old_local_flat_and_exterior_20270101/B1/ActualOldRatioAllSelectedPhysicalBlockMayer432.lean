import ActualOldRatioSelectedPhysicalBlockProduct432
import ActualOldPhysicalMayerColorBlockRegroup432

/-! Exact all-subset scalar regroup of the original finite
degree-truncated optional ratio labels by the same chosen
physical block image. The label sets are disjoint, no
physical covariance or probability factorization assumed.
Each selected block contributes its complete nonempty sum.
Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
noncomputable section
variable {Label Block:Type}[Fintype Label][DecidableEq Label][DecidableEq Block]
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)
variable (a:Label→ℂ)

local instance (b:Block):Fintype (ActualOldRatioNonemptyBlockChoice432 S q b):=
  Fintype.ofFinite _
local instance:Fintype (ActualOldRatioSelectedImage432 S q H):=
  Fintype.ofFinite _

theorem actualOldRatioBlockChoiceSum432(b:Block):
    (∑T:ActualOldRatioNonemptyBlockChoice432 S q b,∏l∈T.val,(Complex.exp (a l)-1))=
      Complex.exp (∑l∈actualOldRatioFiniteBlockFiber432 S q b,a l)-1:=by
  classical
  let F:=actualOldRatioFiniteBlockFiber432 S q b
  let e:ActualOldRatioNonemptyBlockChoice432 S q b≃{t:Finset Label//t∈F.powerset.erase ∅}:=
    Equiv.subtypeEquivRight (fun t=>by simp [ActualOldRatioNonemptyBlockChoice432,F,Finset.mem_powerset,
      Finset.mem_erase,Finset.nonempty_iff_ne_empty,and_comm])
  rw [←actualOldMayerNonemptyExpEq432 F a]
  unfold actualOldNonemptyMayerSubset432
  rw [←Finset.sum_coe_sort]
  exact Fintype.sum_equiv e _ _ (fun t=>rfl)

theorem actualOldRatioAllSelectedBlockMayer432:
    (∑T:ActualOldRatioSelectedImage432 S q H,∏l∈T.val,(Complex.exp(a l)-1))=
      ∏b:H,(Complex.exp (∑l∈actualOldRatioFiniteBlockFiber432 S q b.val,a l)-1):=by
  classical
  let e:=actualOldRatioSelectedBlockSubsetEquiv432 S q H
  calc
    _=∑u:ActualOldRatioAllSelectedBlockChoices432 S q H,
      ∏b:H,∏l∈(u b).val,(Complex.exp(a l)-1):=
      Fintype.sum_equiv e _ _ (fun T=>actualOldRatioOriginalSelectedBlockProduct432 S q H
        (fun l=>Complex.exp(a l)-1) T)
    _=∏b:H,∑T:ActualOldRatioNonemptyBlockChoice432 S q b.val,
        ∏l∈T.val,(Complex.exp(a l)-1):=by rw [Fintype.prod_sum]
    _=_:=by simp_rw [actualOldRatioBlockChoiceSum432]

end
end Step17Source.Occupied.Marked
