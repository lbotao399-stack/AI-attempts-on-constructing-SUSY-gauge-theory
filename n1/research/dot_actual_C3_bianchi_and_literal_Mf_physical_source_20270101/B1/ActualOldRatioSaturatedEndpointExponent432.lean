import B7ActualOldOneUsedRatio432

/-! Original actual ratio exponent on any two nested physical
coordinate reads, SAME full Gram/window/source and comparison
g. Only endpoint subtype changes, complete signed arbitrary-list
chain and repeated ordered endpoints are preserved. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851
open scoped BigOperators Matrix
noncomputable section
variable {I G:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G]
variable (loc:I↪G)(A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ)
variable (β:ℂ)(g:ℝ)
variable (U Sat:Finset I)(hSub:U⊆Sat)

def actualOldRatioEndpointUsedLoc432:U↪G:=
  ⟨fun i=>loc i.val,fun i i' h=>Subtype.ext (loc.injective h)⟩

def actualOldRatioEndpointSaturatedRestrict432(z:↥Sat→ℝ):↥U→ℝ:=
  fun i=>z ⟨i.val,hSub i.property⟩

theorem actualOldRatioEndpointExponentNested432(q:RatioLabel G I)
    (hU:∀i∈ratioEndpoints q,i∈U)(z:↥Sat→ℝ):
    ratioExponent A O j β g (actualOldRatioEndpointUsedLoc432 loc U)
      (actualOldRatioEndpointSaturatedRestrict432 U Sat hSub z)
      (actualOldRatioRestrictLabel432 U q hU)=
    ratioExponent A O j β g (actualOldRatioEndpointUsedLoc432 loc Sat) z
      (actualOldRatioRestrictLabel432 Sat q (fun i hi=>hSub (hU i hi))):=by
  cases q <;> rfl

theorem actualOldRatioEndpointMayerNested432(q:RatioLabel G I)
    (hU:∀i∈ratioEndpoints q,i∈U)(z:↥Sat→ℝ):
    Complex.exp (ratioExponent A O j β g (actualOldRatioEndpointUsedLoc432 loc U)
      (actualOldRatioEndpointSaturatedRestrict432 U Sat hSub z)
      (actualOldRatioRestrictLabel432 U q hU))-1=
    Complex.exp (ratioExponent A O j β g (actualOldRatioEndpointUsedLoc432 loc Sat) z
      (actualOldRatioRestrictLabel432 Sat q (fun i hi=>hSub (hU i hi))))-1:=by
  rw [actualOldRatioEndpointExponentNested432 loc A O j β g U Sat hSub q hU]

variable {Label:Type}[DecidableEq Label]
variable (T:Finset Label)(label:Label→RatioLabel G I)
variable (hU:∀l∈T,∀i∈ratioEndpoints (label l),i∈U)

def actualOldRatioEndpointSelectedProduct432(z:↥U→ℝ):ℂ:=
  ∏l:T,(Complex.exp (ratioExponent A O j β g (actualOldRatioEndpointUsedLoc432 loc U)
    z (actualOldRatioRestrictLabel432 U (label l.val) (hU l.val l.property)))-1)

theorem actualOldRatioEndpointSelectedProductNested432(z:↥Sat→ℝ):
    actualOldRatioEndpointSelectedProduct432 loc A O j β g U T label hU
      (actualOldRatioEndpointSaturatedRestrict432 U Sat hSub z)=
    actualOldRatioEndpointSelectedProduct432 loc A O j β g Sat T label
      (fun l hl i hi=>hSub (hU l hl i hi)) z:=by
  unfold actualOldRatioEndpointSelectedProduct432
  apply Finset.prod_congr rfl
  intro l _
  exact actualOldRatioEndpointMayerNested432 loc A O j β g U Sat hSub
    (label l.val) (hU l.val l.property) z

end
end Step17Source.Occupied.Marked
