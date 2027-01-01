import ActualOldRatioSaturatedEndpointExponent432
import ActualOldRatioCommonSaturatedObserverRaw432
import ActualOldRatioOriginalOwnerWeightSplit432

/-! Direct actual original ordered ratio exponent part of the
simultaneous Sat observer. Same full Gram, j, windows and
comparison g. Only the observer with ratio omitted must now
be shown equal from genuine original canonical unit/guard/read
source. The actual ratio product is restored exactly once. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851
open scoped BigOperators Matrix
noncomputable section
variable {I G Label Block:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G]
  [Fintype Label][DecidableEq Label][DecidableEq Block]
variable (loc:I↪G)(A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ)
variable (β:ℂ)(g:ℝ)
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)
local notation "Sel"=>ActualOldRatioSelectedImage432 S q H
variable (label:Label→RatioLabel G I)(Used:Sel→Finset I)(Sat:Finset I)
variable (hSub:∀T,Used T⊆Sat)
variable (hEnds:∀T:Sel,∀l∈T.val,∀i∈ratioEndpoints(label l),i∈Used T)
variable (hSat:∀l∈S,q l∈H→∀i∈ratioEndpoints(label l),i∈Sat)

def actualOldRatioFullSaturatedExponent432(l:Label)(z:↥Sat→ℝ):ℂ:=
  if hl:l∈S∧q l∈H then
    ratioExponent A O j β g (actualOldRatioEndpointUsedLoc432 loc Sat) z
      (actualOldRatioRestrictLabel432 Sat (label l) (hSat l hl.1 hl.2))
  else 0

local notation "a"=>actualOldRatioFullSaturatedExponent432 loc A O j β g S q H label Sat hSat

theorem actualOldRatioSelectedSaturatedProductExact432(T:Sel)(z:↥Sat→ℝ):
    actualOldRatioEndpointSelectedProduct432 loc A O j β g (Used T) T.val label
      (hEnds T) (actualOldRatioSaturatedRestriction432 Used Sat hSub T z)=
    ∏l∈T.val,(Complex.exp(a l z)-1):=by
  rw [show actualOldRatioSaturatedRestriction432 Used Sat hSub T z=
    actualOldRatioEndpointSaturatedRestrict432 (Used T) Sat (hSub T) z from rfl,
    actualOldRatioEndpointSelectedProductNested432]
  unfold actualOldRatioEndpointSelectedProduct432
  rw [←Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro l hl
  have hls:l∈S:=T.property.1 hl
  have him:q l∈H:=T.property.2 ▸ Finset.mem_image_of_mem q hl
  simp [actualOldRatioFullSaturatedExponent432,hls,him]

variable (F0 V0 W0:∀T:Sel,(↥(Used T)→ℝ)→ℂ)
variable (F W:(↥Sat→ℝ)→ℂ)
/-- This hWeight is the literal original owner scalar split
from actualOldRatioOriginalOwnerWeightSplit432, with genuine
B7 full-source selected original ratio label roster. No ratio
division or second amplitude. -/
variable (hWeight:∀T:Sel,∀z:↥(Used T)→ℝ,W0 T z=V0 T z*
  actualOldRatioEndpointSelectedProduct432 loc A O j β g (Used T) T.val label (hEnds T) z)
variable (hOmitted:∀T:Sel,∀z:↥Sat→ℝ,
  F0 T (actualOldRatioSaturatedRestriction432 Used Sat hSub T z)*
    V0 T (actualOldRatioSaturatedRestriction432 Used Sat hSub T z)=F z*W z)

theorem actualOldRatioOriginalSaturatedPointwiseObserver432(T:Sel)(z:↥Sat→ℝ):
    F0 T (actualOldRatioSaturatedRestriction432 Used Sat hSub T z)*
      W0 T (actualOldRatioSaturatedRestriction432 Used Sat hSub T z)=
    F z*actualOldRatioSubsetWeight432 W a T.val z:=by
  rw [hWeight,←mul_assoc,hOmitted,
    actualOldRatioSelectedSaturatedProductExact432 loc A O j β g S q H label Used Sat hSub hEnds hSat]
  unfold actualOldRatioSubsetWeight432
  ring

end
end Step17Source.Occupied.Marked
