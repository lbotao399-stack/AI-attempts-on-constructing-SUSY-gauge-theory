import ActualOldFirstFiniteBirthBasisBank432
import ActualOldFinalKCommonProductBasisPrice432

/-! Actual first old birth common scalar charge before Wick.
The physical raw current mark price, numbered actual E copies,
optional occurrences, WHOLE final merged K basis price,
complete comparison word basis price and incidence divisor
enter once. Actual canonical raw sign and field-order phase
have unit norm. No scalar-normalization or owner factorization. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x))
variable (T:ActualOldFinalMergedKBranchData432 (K:=K) D R)

private theorem actualOldNumberedListScalarPrice432 {L:Type}
    (l:List L)(f:L→ℂ)(q:L→ℝ)(h:∀i∈l,‖f i‖≤q i):
    ‖(l.map f).prod‖≤(l.map q).prod:=by
  induction l with
  | nil=>simp
  | cons i is ih=>
    simp only [List.map_cons,List.prod_cons,norm_mul]
    have hi:=h i (by simp)
    have ht:=ih (fun j hj=>h j (by simp [hj]))
    exact mul_le_mul hi ht (norm_nonneg _) ((norm_nonneg _).trans hi)

def actualOldFirstBirthScalarPrice432
    (markPrice:ℝ)(oldPrice:(Σe:E,Fin (mult e))→ℝ)(optionalPrice:S→ℝ)
    (kPrice compPrice divPrice:ℝ):ℝ:=
  markPrice*(R.oldE.map oldPrice).prod*(R.optionalS.map optionalPrice).prod*
    kPrice*compPrice*divPrice

theorem actualOldFirstBirthScalarPrice_bound432
    (β hPhys t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(d0:ℂ)
    (markPrice:ℝ)(oldPrice:(Σe:E,Fin (mult e))→ℝ)(optionalPrice:S→ℝ)
    (kPrice compPrice divPrice:ℝ)
    (hMark:‖actualOldCompleteRawMarkLocal432 β hPhys t U α B.mark‖≤markPrice)
    (hOld:∀e∈R.oldE,‖oldScalar e.1‖≤oldPrice e)
    (hOptional:∀s∈R.optionalS,‖optionalScalar s‖≤optionalPrice s)
    (hK:‖actualOutputCoefficient B.oldBasis
      (actualOldMergedKProduct432 D T.roster U baseK
        (actualOldCompleteRawMarkReplacement432 U B.mark))‖≤kPrice)
    (hComp:‖actualOutputCoefficient B.comparisonBasis
      (u.term.1 • actualComparisonCanonicalSymbol u.term.2)‖≤compPrice)
    (hDiv:‖d0‖≤divPrice):
    ‖actualOldFirstRawBirthChosenWordScalar432 D R B T β hPhys t U α
        oldScalar optionalScalar baseK u d0‖≤
      actualOldFirstBirthScalarPrice432 R markPrice oldPrice optionalPrice kPrice compPrice divPrice:=by
  have hSign:‖B.rawSign‖=1:=
    (actualOldRawCanonicalLength _ _ _ B.canonical).1
  have hE:=actualOldNumberedListScalarPrice432 R.oldE (fun e=>oldScalar e.1) oldPrice hOld
  have hS:=actualOldNumberedListScalarPrice432 R.optionalS optionalScalar optionalPrice hOptional
  have h0:0≤markPrice:=(norm_nonneg _).trans hMark
  have h1:0≤(R.oldE.map oldPrice).prod:=(norm_nonneg _).trans hE
  have h2:0≤(R.optionalS.map optionalPrice).prod:=(norm_nonneg _).trans hS
  have h3:0≤kPrice:=(norm_nonneg _).trans hK
  have h4:0≤compPrice:=(norm_nonneg _).trans hComp
  have h5:0≤divPrice:=(norm_nonneg _).trans hDiv
  unfold actualOldFirstRawBirthChosenWordScalar432 actualOldFirstBirthScalarPrice432
  simp only [norm_mul,norm_pow,hSign,Complex.norm_I,one_pow,mul_one]
  gcongr <;> first |exact hMark |exact hE |exact hS |exact hK |exact hComp |exact hDiv

end
end Step17Source.Occupied.Marked
