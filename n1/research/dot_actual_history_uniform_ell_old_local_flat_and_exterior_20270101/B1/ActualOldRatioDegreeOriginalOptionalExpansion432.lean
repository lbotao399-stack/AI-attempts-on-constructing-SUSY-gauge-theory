import ActualOldRatioAllSelectedPhysicalBlockMayer432
import ActualLemma11OptionalVariantExpansion432

/-! Direct actual original finite optional expansion on the
cofinal ratio degree roster, exactly one available variant per
literal ratio label. Its true selected subtype injects into
original RatioLabel; B7 same-Used evaluation consumes that same
embedding. Absent key is original factor one and no support.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851
open scoped BigOperators Matrix
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable (H:ℕ)
local notation "Label"=>ActualOldRatioDegreeRoster432 (G:=G)(I:=I) H
local instance:Fintype Label:=by infer_instance
local instance:DecidableEq Label:=Classical.decEq _
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(s:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)
def actualOldRatioDegreeSelectedEmbedding432(T:Finset Label):T↪RatioLabel G I where
  toFun a:=actualOldRatioDegreeRosterLabel432 H a.val
  inj' a b he:=Subtype.ext (actualOldRatioDegreeRosterLabelInj432 H he)

def actualOldRatioDegreeMayer432(a:Label):ℂ:=
  Complex.exp (ratioExponent A O s β g loc z (actualOldRatioDegreeRosterLabel432 H a))-1

theorem actualOldRatioDegreeSelectedMayerEq432(T:Finset Label)(a:T):
    selectedRatioMayer A O s β g loc (actualOldRatioDegreeSelectedEmbedding432 H T) a z=
      actualOldRatioDegreeMayer432 H A O s β g loc z a.val:=rfl

/-- Literal one variant per actual degree label. This is the
original optional expansion, including the absent factor 1.
No arbitrary selected scalar subset covariance asserted. -/
theorem actualOldRatioDegreeOptionalExpansion432:
    (∏a:Label,(1+actualOldRatioDegreeMayer432 H A O s β g loc z a))=
      ∑choice:Label→Option Unit,∏a:Label,
        actualOptionalVariantValue
          (fun a (_:Unit)=>actualOldRatioDegreeMayer432 H A O s β g loc z a) a (choice a):=by
  simpa using actualOptionalExclusiveExpansion
    (fun a (_:Unit)=>actualOldRatioDegreeMayer432 H A O s β g loc z a)

/-- Each literal optional subset T of that degree roster appears
once in the full finite product. Numerical values use the exact
original selected ratio law. -/
theorem actualOldRatioDegreePowersetExpansion432:
    (∏a:Label,(1+actualOldRatioDegreeMayer432 H A O s β g loc z a))=
      ∑T∈(Finset.univ:Finset Label).powerset,∏a∈T,actualOldRatioDegreeMayer432 H A O s β g loc z a:=
  (actualOldFullMayerSubsetProduct432 Finset.univ
    (actualOldRatioDegreeMayer432 H A O s β g loc z)).symm

end
end Step17Source.Occupied.Marked
