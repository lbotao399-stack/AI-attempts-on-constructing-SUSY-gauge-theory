import ActualIntrinsicEmittedGeometryJan02

/-! Actual emitted labels present in the literal q roster. This is
the fresh input role type for the next direct master, not the type of
all conceivable support/anchor pairs. All explicit anchor receipts
are then derived from actual preceding q records.
Source candidate; no native replay. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Site Q E K Mark Read:Type*} [DecidableEq Site][DecidableEq Q]
  [DecidableEq E][DecidableEq K]
variable (S:ActualExplicitPriorEmissionShapeJan02 Q E K Mark Read)
variable (G:ActualIntrinsicEmissionGeometryJan02 (Site:=Site) S)
local notation "IE" => ActualIntrinsicRegularEmissionJan02 Site E
local notation "IK" => ActualIntrinsicFlaggedEmissionJan02 Site K

def actualIntrinsicPresentEJan02:Finset IE:=
  (S.keys.filterMap (fun q=>match actualIntrinsicEmissionJan02 S G q with
    | .inl e=>some e
    | .inr _=>none)).toFinset

def actualIntrinsicPresentKJan02:Finset IK:=
  (S.keys.filterMap (fun q=>match actualIntrinsicEmissionJan02 S G q with
    | .inr k=>some k
    | .inl _=>none)).toFinset

local notation "PE" => ↥(actualIntrinsicPresentEJan02 S G)
local notation "PK" => ↥(actualIntrinsicPresentKJan02 S G)
local notation "PQ" => {q:Q//q∈S.keys}

theorem actualPresentEMemJan02(e:IE):
    e∈actualIntrinsicPresentEJan02 S G↔
      ∃q∈S.keys,actualIntrinsicEmissionJan02 S G q=.inl e:=by
  simp only [actualIntrinsicPresentEJan02,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨q,hq,h⟩
    split at h
    next e' he=> exact ⟨q,hq,he.trans (congrArg Sum.inl (Option.some.inj h))⟩
    next=>contradiction
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,by simp [h]⟩

theorem actualPresentKMemJan02(k:IK):
    k∈actualIntrinsicPresentKJan02 S G↔
      ∃q∈S.keys,actualIntrinsicEmissionJan02 S G q=.inr k:=by
  simp only [actualIntrinsicPresentKJan02,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨q,hq,h⟩
    split at h
    next k' hk=>exact ⟨q,hq,hk.trans (congrArg Sum.inr (Option.some.inj h))⟩
    next=>contradiction
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,by simp [h]⟩

def actualPresentEmissionJan02(q:PQ):PE⊕PK:=
  match h:actualIntrinsicEmissionJan02 S G q.val with
  | .inl e=>.inl ⟨e,(actualPresentEMemJan02 S G e).mpr ⟨q.val,q.property,h⟩⟩
  | .inr k=>.inr ⟨k,(actualPresentKMemJan02 S G k).mpr ⟨q.val,q.property,h⟩⟩

def actualPresentIntrinsicShapeJan02:
    ActualExplicitPriorEmissionShapeJan02 PQ PE PK Mark Read where
  keys:=S.keys.attach
  nodup:=S.nodup.attach
  emission:=actualPresentEmissionJan02 S G
  reads:=fun q I=>S.reads q.val I

def actualPresentPriorQSupportJan02(q:PQ):Finset Site:=G.X q.val
def actualPresentPriorEAnchorJan02(e:PE):Site:=e.val.anchor
def actualPresentPriorKAnchorJan02(k:PK):Site:=k.val.anchor
def actualPresentPriorKSupportJan02(k:PK):Finset Site:=k.val.X
def actualPresentPriorKFlagsJan02(k:PK):Finset Site:=k.val.D

theorem actualPresentPriorEAnchorMemJan02(e:PE):e.val.anchor∈e.val.X:=
  actualIntrinsicRegularRootMemJan02 S G e.val
    ((actualPresentEMemJan02 S G e.val).mp e.property)

theorem actualPresentPriorKFlagsDataJan02(k:PK):
    k.val.anchor∈k.val.X∧k.val.D.Nonempty∧k.val.D⊆k.val.X:=
  actualIntrinsicFlaggedDataJan02 S G k.val
    ((actualPresentKMemJan02 S G k.val).mp k.property)

/-- The literal historical exceptional coefficient anchor
for the original (119.5) farthest-slot weight. The current
rooted hit site z∈X is NOT a new coefficient anchor. -/
theorem actualPresentPriorKAnchorMemJan02(k:PK):
    actualPresentPriorKAnchorJan02 S G k∈actualPresentPriorKSupportJan02 S G k:=
  (actualPresentPriorKFlagsDataJan02 S G k).1

theorem actualPresentPriorGroupedESupportJan02(e:PE):
    (((actualPresentIntrinsicShapeJan02 S G).keys.filter
      (fun q=>decide ((actualPresentIntrinsicShapeJan02 S G).emission q=.inl e))).toFinset).biUnion
        (actualPresentPriorQSupportJan02 S G)=e.val.X:=by
  classical
  obtain ⟨q,hq,hqE⟩:=(actualPresentEMemJan02 S G e.val).mp e.property
  have hqE':actualPresentEmissionJan02 S G ⟨q,hq⟩=.inl e:=by
    unfold actualPresentEmissionJan02
    split <;> simp_all
  ext x
  simp only [actualPresentIntrinsicShapeJan02,actualPresentPriorQSupportJan02,
    Finset.mem_biUnion,List.mem_toFinset,List.mem_filter]
  constructor
  · rintro ⟨u,⟨_,hu⟩,hx⟩
    have hu':actualIntrinsicEmissionJan02 S G u.val=.inl e.val:=by
      unfold actualPresentEmissionJan02 at hu
      split at hu
      next _ h=>simpa [Sum.inl.inj (of_decide_eq_true hu)] using h
      next=>contradiction
    have hk:=actualIntrinsicRegularGeometryJan02 S G u.val e.val hu'
    simpa [hk.2.1] using hx
  · intro hx
    have hk:=actualIntrinsicRegularGeometryJan02 S G q e.val hqE
    exact ⟨⟨q,hq⟩,⟨List.mem_attach _ _,decide_eq_true_eq.mpr hqE'⟩,hk.2.1.symm ▸ hx⟩

/- In current master instantiate
  Q := PQ, E := PE, K := PK,
  priorShape := actualPresentIntrinsicShapeJan02 S G,
  priorRaw U q I A := oldRaw U q.val I A,
  priorPrice U q I A := oldPrice U q.val I A,
  priorQSupport := actualPresentPriorQSupportJan02 S G,
  priorEAnchor := actualPresentPriorEAnchorJan02 S G.
priorEAnchorMem follows by rewriting actualPresentPriorGroupedESupportJan02
and actualPresentPriorEAnchorMemJan02, independent of positive mult.
The actual KPacking original and assigned flag fields are respectively
actualPresentPriorKSupportJan02 and actualPresentPriorKFlagsJan02,
with true chosen packing and actual Bad coverage from preceding source.
priorKAnchor := actualPresentPriorKAnchorJan02 S G.
The exact historical K anchor membership receipt is
actualPresentPriorKAnchorMemJan02. No choice of the current hit site z.
The original q support, raw/price/reads and occurrence order are unchanged.
-/
end
end Step17Source.Occupied.Marked
