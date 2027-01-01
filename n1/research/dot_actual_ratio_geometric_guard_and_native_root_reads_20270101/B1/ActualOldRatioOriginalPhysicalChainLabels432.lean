import ActualOldRatioColorPacketClosure432
import ActualSelectedRatioOccurrence432

/-! Literal Original ratio label source c7aa91cafdd01de22a027bd348d8a7f26af2bdf4,
n1/research/native_referee_source_packet190_20261231/native-drafts/numerical/
ActualSelectedRatioOccurrence432.lean. Its .quadratic i j x l
retains arbitrary LIST l. Generate every correct color
resolution of fixed PHYSICAL ordered chain as an actual
RatioLabel (not a new numerical coefficient or new label).
The complete active endpoint color receipt is original
linkwise active geometry. Actual before-graph selected
candidate roster population remains named.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (loc:I↪Col)

inductive ActualOldRatioPhysicalChainKey432(N:ℕ+) where
  | linear (i:Link N.val)
  | quadratic (i j x:Link N.val) (l:List(Link N.val))

def actualOldRatioPhysicalChainKey432:
    RatioLabel Col I→ActualOldRatioPhysicalChainKey432 N
  | .linear i=>.linear (loc i).1
  | .quadratic i j x l=>.quadratic (loc i).1 (loc j).1 x.1 (l.map Prod.fst)

theorem actualOldRatioPhysicalChainFullReads432(a b:RatioLabel Col I)
    (h:actualOldRatioPhysicalChainKey432 loc a=actualOldRatioPhysicalChainKey432 loc b):
    (ratioFullReads loc a).map Prod.fst=(ratioFullReads loc b).map Prod.fst:=by
  cases a <;> cases b <;> simp_all [actualOldRatioPhysicalChainKey432,ratioFullReads]

theorem actualOldRatioPhysicalChainLeftReads432(a b:RatioLabel Col I)
    (h:actualOldRatioPhysicalChainKey432 loc a=actualOldRatioPhysicalChainKey432 loc b):
    (actualOldRatioLeftGramPositions432 loc a).map Prod.fst=
      (actualOldRatioLeftGramPositions432 loc b).map Prod.fst:=by
  cases a <;> cases b <;> simp_all [actualOldRatioPhysicalChainKey432,
    actualOldRatioLeftGramPositions432,List.map_dropLast]

/-- Actual physical active endpoint whole-color property:
all three colors exist at every active physical link. -/
variable (hColor:∀i:I,∀c:Fin 3,∃j:I,loc j=((loc i).1,c))

def actualOldRatioEndpointColor432(i:I)(c:Fin 3):I:=
  Classical.choose (hColor i c)
theorem actualOldRatioEndpointColorLoc432(i:I)(c:Fin 3):
    loc(actualOldRatioEndpointColor432 loc hColor i c)=((loc i).1,c):=
  Classical.choose_spec _

/-- A color resolution has 3 endpoint/first-node colors
and one actual color at every numbered further E node.
The list length is arbitrary. Every coordinate choice
is retained including repeated physical link positions. -/
def ActualOldRatioFullColorResolution432(l:List Col):Type:=
  Fin 3×Fin 3×Fin 3×(Fin l.length→Fin 3)

local notation "Color" l=>ActualOldRatioFullColorResolution432 l

def actualOldRatioColoredRest432(l:List Col)(c:Fin l.length→Fin 3):List Col:=
  List.ofFn (fun k=>((l.get k).1,c k))

theorem actualOldRatioColoredRestPhysical432(l:List Col)(c:Fin l.length→Fin 3):
    (actualOldRatioColoredRest432 l c).map Prod.fst=l.map Prod.fst:=by
  apply List.ext_get
  · simp [actualOldRatioColoredRest432]
  · intro n h1 h2
    simp [actualOldRatioColoredRest432,List.getElem_ofFn,List.getElem_map]

def actualOldRatioLinearColorVariant432(i:I)(c:Fin 3):RatioLabel Col I:=
  .linear(actualOldRatioEndpointColor432 loc hColor i c)

def actualOldRatioQuadraticColorVariant432(i j:I)(x:Col)(l:List Col)(c:Color l):
    RatioLabel Col I:=
  .quadratic (actualOldRatioEndpointColor432 loc hColor i c.1)
    (actualOldRatioEndpointColor432 loc hColor j c.2.1)
    (x.1,c.2.2.1) (actualOldRatioColoredRest432 l c.2.2.2)

theorem actualOldRatioLinearColorVariantKey432(i:I)(c:Fin 3):
    actualOldRatioPhysicalChainKey432 loc (actualOldRatioLinearColorVariant432 loc hColor i c)=
      actualOldRatioPhysicalChainKey432 loc (.linear i):=by
  simp [actualOldRatioPhysicalChainKey432,actualOldRatioLinearColorVariant432,
    actualOldRatioEndpointColorLoc432]

theorem actualOldRatioQuadraticColorVariantKey432(i j:I)(x:Col)(l:List Col)(c:Color l):
    actualOldRatioPhysicalChainKey432 loc (actualOldRatioQuadraticColorVariant432 loc hColor i j x l c)=
      actualOldRatioPhysicalChainKey432 loc (.quadratic i j x l):=by
  simp [actualOldRatioPhysicalChainKey432,actualOldRatioQuadraticColorVariant432,
    actualOldRatioEndpointColorLoc432,actualOldRatioColoredRestPhysical432]

theorem actualOldRatioQuadraticColorVariantInjective432(i j:I)(x:Col)(l:List Col):
    Function.Injective (actualOldRatioQuadraticColorVariant432 loc hColor i j x l):=by
  intro c d he
  have he':actualOldRatioEndpointColor432 loc hColor i c.1=
      actualOldRatioEndpointColor432 loc hColor i d.1 ∧
    actualOldRatioEndpointColor432 loc hColor j c.2.1=
      actualOldRatioEndpointColor432 loc hColor j d.2.1 ∧
    (x.1,c.2.2.1)=(x.1,d.2.2.1)∧
    actualOldRatioColoredRest432 l c.2.2.2=actualOldRatioColoredRest432 l d.2.2.2:=by
    simpa [actualOldRatioQuadraticColorVariant432] using he
  rcases he' with ⟨hi,hj,hx,hl⟩
  have hi':c.1=d.1:=by
    have h:=congrArg loc hi
    simp [actualOldRatioEndpointColorLoc432] at h
    exact h
  have hj':c.2.1=d.2.1:=by
    have h:=congrArg loc hj
    simp [actualOldRatioEndpointColorLoc432] at h
    exact h
  have hx':c.2.2.1=d.2.2.1:=congrArg Prod.snd hx
  have hl':c.2.2.2=d.2.2.2:=by
    funext k
    have h:=congrArg (fun a:List Col=>a[k.val]?) hl
    simpa [actualOldRatioColoredRest432,List.getElem?_ofFn,k.isLt] using h
  exact Prod.ext hi' (Prod.ext hj' (Prod.ext hx' hl'))

theorem actualOldRatioFullColorResolutionCard432(l:List Col):
    Fintype.card (Color l)=3^(l.length+3):=by
  simp [ActualOldRatioFullColorResolution432,Fintype.card_prod,Fintype.card_fun,pow_add]
  ring

/-- Every actual original label with this physical ordered
chain key is one of the generated complete color variants,
not just a subset. Select its own endpoint and numbered
interior colors; physical key fixes each link at its position. -/
theorem actualOldRatioQuadraticColorVariantSurjectivity432
    (i j:I)(x:Col)(l:List Col)
    (a:RatioLabel Col I)
    (h:actualOldRatioPhysicalChainKey432 loc a=
      actualOldRatioPhysicalChainKey432 loc (.quadratic i j x l)):
    ∃c:Color l,actualOldRatioQuadraticColorVariant432 loc hColor i j x l c=a:=by
  cases a with
  | linear k=>simp [actualOldRatioPhysicalChainKey432] at h
  | quadratic i' j' x' l'=>
    have hp:(loc i').1=(loc i).1∧(loc j').1=(loc j).1∧x'.1=x.1∧
      l'.map Prod.fst=l.map Prod.fst:=by simpa [actualOldRatioPhysicalChainKey432] using h
    rcases hp with ⟨hi,hj,hx,hl⟩
    have hn:l.length=l'.length:=by simpa using (congrArg List.length hl).symm
    let c:Color l:=((loc i').2,(loc j').2,x'.2,fun k=>(l'.get (k.cast hn)).2)
    refine ⟨c,?_⟩
    have hi':actualOldRatioEndpointColor432 loc hColor i (loc i').2=i':=by
      apply loc.injective
      rw [actualOldRatioEndpointColorLoc432]
      exact Prod.ext hi.symm rfl
    have hj':actualOldRatioEndpointColor432 loc hColor j (loc j').2=j':=by
      apply loc.injective
      rw [actualOldRatioEndpointColorLoc432]
      exact Prod.ext hj.symm rfl
    have hl':actualOldRatioColoredRest432 l c.2.2.2=l':=by
      apply List.ext_get
      · simp [actualOldRatioColoredRest432,hn]
      · intro k hk hk'
        have hlink:=congrArg (fun a:List (Link N.val)=>a[k]?) hl
        have hlink':(l.get ⟨k,by simpa [actualOldRatioColoredRest432] using hk⟩).1=
          (l'.get ⟨k,hk'⟩).1:=by simpa [List.getElem?_map,hk',actualOldRatioColoredRest432] using hlink.symm
        simp [actualOldRatioColoredRest432,c,List.getElem_ofFn,hlink',Prod.ext_iff]
    simp [actualOldRatioQuadraticColorVariant432,c,hi',hj',hx,hl']

/-- True complete original label fiber, exact 3^(n+2)
enumeration. No assumption that an arbitrary selected
sub-roster contains the whole fiber. -/
def actualOldRatioQuadraticColorFiberEquiv432(i j:I)(x:Col)(l:List Col):
    Color l≃{a:RatioLabel Col I//
      actualOldRatioPhysicalChainKey432 loc a=
      actualOldRatioPhysicalChainKey432 loc (.quadratic i j x l)}:=
  Equiv.ofBijective
    (fun c=>⟨actualOldRatioQuadraticColorVariant432 loc hColor i j x l c,
      actualOldRatioQuadraticColorVariantKey432 loc hColor i j x l c⟩)
    ⟨fun c d h=>actualOldRatioQuadraticColorVariantInjective432 loc hColor i j x l (congrArg Subtype.val h),
      fun a=>by
        obtain ⟨c,hc⟩:=actualOldRatioQuadraticColorVariantSurjectivity432 loc hColor i j x l a.val a.property
        exact ⟨c,Subtype.ext hc⟩⟩

end
end Step17Source.Occupied.Marked
