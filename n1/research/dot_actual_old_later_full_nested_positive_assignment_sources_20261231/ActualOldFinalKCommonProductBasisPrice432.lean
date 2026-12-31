import ActualOldFinalMergedKAssignedProduct432
import ActualOldPositiveExteriorWeightedRadius432

/-! True startup final merged K: chart-uniform per-key/per-basis
positive envelope BEFORE all chosen old reference assignments
or ordered K product are summed. Actual same-label equivalences
of the physical reference O/C shapes remain required; not a
supremum of already-summed K or per-initial-owner factorization. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read K Chart:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (W0:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
variable (W:Chart→ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))

local instance (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))(A:Basis):
    Fintype (ActualOldStartupReferenceAssignment432 W A):=by
  let key:=actualOldStartupComparisonKey432 A
  let O:=W.openBank.bank
  let C:=W.pairBank.bank
  letI (i:Fin _):Fintype (OpenOccurrence key O i):=by
    letI : ∀out:SignedSlot (Slot N.val),Fintype (O.Path (key i) out):=
      fun out=>O.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:ActualSlots (Slot N.val)):Fintype (C.Path (key i) j):=
    C.finite (key i) j
  unfold ActualOldStartupReferenceAssignment432 ActualPhysicalAssignment
  infer_instance

/-- Fixed reference labelled roster, with actual physical
basis and O/C assignment shape transported for each held
chart (actual structural source relation required). -/
def actualOldFinalKCommonBasisPrice432
    (price:K→ActualOldStartupKReferenceChoice432 W0→Basis→ℝ)(i:K)(A:Basis):ℝ:=
  ∑c:ActualOldStartupKReferenceChoice432 W0,price i c A

theorem actualOldFinalKCommonBasisPrice_bound432
    (e:∀z,ActualOldStartupKReferenceChoice432 W0≃ActualOldStartupKReferenceChoice432 (W z))
    (U:Chart→Config N.val)
    (hit:Chart→Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Chart→Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:Chart→K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (price:K→ActualOldStartupKReferenceChoice432 W0→Basis→ℝ)
    (hPrice:∀z i c A,‖actualOutputCoefficient A
      (actualOldFinalKReferenceAssignedValue432 D P (W z) (U z) (hit z) (J z) (R z) i (e z c))‖
        ≤price i c A)
    (z:Chart)(i:K)(A:Basis):
    ‖actualOutputCoefficient A (actualOldMergedKValue432 D P (U z)
        (fun i=>actualOldStartupMergedKBase432 (W z) (J z) (R z i)) (hit z) i)‖≤
      actualOldFinalKCommonBasisPrice432 W0 price i A:=by
  classical
  rw [actualOldFinalKValue_eq_referenceChoiceSum432,map_sum]
  unfold actualOldFinalKCommonBasisPrice432
  rw [←(e z).sum_comp]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _=>hPrice z i c A)

/-- Exact positive ordered product convolution on original
final K keys. No initial owner product expansion. -/
def actualOldFinalKCommonProductBasisPrice432
    (price:K→ActualOldStartupKReferenceChoice432 W0→Basis→ℝ):
    List K→Basis→ℝ
  | []=>fun A=>if A=∅ then 1 else 0
  | i::is=>actualOldPositiveExteriorBasisProduct432
    (actualOldFinalKCommonBasisPrice432 W0 price i)
    (actualOldFinalKCommonProductBasisPrice432 price is)

theorem actualOldFinalKCommonProductBasisPrice_bound432
    (e:∀z,ActualOldStartupKReferenceChoice432 W0≃ActualOldStartupKReferenceChoice432 (W z))
    (U:Chart→Config N.val)
    (hit:Chart→Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Chart→Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:Chart→K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (price:K→ActualOldStartupKReferenceChoice432 W0→Basis→ℝ)
    (hPrice:∀z i c A,‖actualOutputCoefficient A
      (actualOldFinalKReferenceAssignedValue432 D P (W z) (U z) (hit z) (J z) (R z) i (e z c))‖
        ≤price i c A)
    (z:Chart)(is:List K)(A:Basis):
    ‖actualOutputCoefficient A
      ((is.map (actualOldMergedKValue432 D P (U z)
        (fun i=>actualOldStartupMergedKBase432 (W z) (J z) (R z i)) (hit z))).prod)‖≤
      actualOldFinalKCommonProductBasisPrice432 W0 price is A:=by
  classical
  induction is generalizing A with
  | nil=>
    have h1:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:OldInheritedExt432 N.val):=by
      simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
    simp [actualOldFinalKCommonProductBasisPrice432,←h1,actualOutputCoefficient]
  | cons i is ih=>
    simp only [List.map_cons,List.prod_cons,actualOldFinalKCommonProductBasisPrice432]
    exact actualOldPositiveExteriorBasisProduct_bound432 _ _ _ _
      (fun A=>actualOldFinalKCommonBasisPrice_bound432 D P W0 W e U hit J R price hPrice z i A)
      ih A

theorem actualOldFinalKCommonProductBasisPrice_nonneg432
    (price:K→ActualOldStartupKReferenceChoice432 W0→Basis→ℝ)
    (hp:∀i c A,0≤price i c A)(is:List K)(A:Basis):
    0≤actualOldFinalKCommonProductBasisPrice432 W0 price is A:=by
  classical
  induction is generalizing A with
  | nil=>simp [actualOldFinalKCommonProductBasisPrice432] <;> positivity
  | cons i is ih=>
    exact actualOldPositiveExteriorBasisProduct_nonneg432 _ _
      (fun A=>Finset.sum_nonneg fun c _=>hp i c A) ih A

/-- General absolute physical input radius. Ordered K
multiplication only pays each actual final key once and
does not require ρ≤1. -/
theorem actualOldFinalKCommonProductBasisPrice_weightedMass432
    (ρ:ℝ)(hρ:0≤ρ)(price:K→ActualOldStartupKReferenceChoice432 W0→Basis→ℝ)
    (hp:∀i c A,0≤price i c A)(is:List K):
    (∑A:Basis,ρ^A.card*actualOldFinalKCommonProductBasisPrice432 W0 price is A)≤
      (is.map (fun i=>∑A:Basis,ρ^A.card*actualOldFinalKCommonBasisPrice432 W0 price i A)).prod:=by
  classical
  induction is with
  | nil=>simp [actualOldFinalKCommonProductBasisPrice432,Finset.sum_ite_eq']
  | cons i is ih=>
    simp only [List.map_cons,List.prod_cons,actualOldFinalKCommonProductBasisPrice432]
    refine (actualOldPositiveExteriorBasisProduct_weightedMass432 ρ hρ _ _
      (fun A=>Finset.sum_nonneg fun c _=>hp i c A)
      (actualOldFinalKCommonProductBasisPrice_nonneg432 W0 price hp is)).trans ?_
    exact mul_le_mul_of_nonneg_left ih
      (Finset.sum_nonneg fun A _=>mul_nonneg (pow_nonneg hρ _)
        (Finset.sum_nonneg fun c _=>hp i c A))

end
end Step17Source.Occupied.Marked
