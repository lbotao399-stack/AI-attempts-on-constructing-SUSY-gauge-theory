import Step05ActualFirstOwnerFineLinkFiberCount432
import ActualLemma11ReferenceComponentArrays432
import OriginalActualGeneratedAncillaryQueryCounts851

/-! Original first physical ancillary query count: hard-fine gauge
link parent 2L, one grouped full-color log per link, actual shared
tree/frame/connector tag once. Reuse the original generated owner
query roster, not an independently chosen halo. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualGeneratedAncillaryQueryCounts851 XuGap.ActualOwnerAncillaryCount851
  XuGap.ActualSeedOwnerCardinality851
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (o:originalFullSeedComponent851 sites r)

def actualFirstTagBase432 : ActualReferenceTag M→NativeSite M.val
  | .tree y=>y
  | .frame y=>y
  | .connector y _=>y

def actualFirstTagCode432 : ActualReferenceTag M→Fin 6
  | .tree _=>0
  | .frame _=>1
  | .connector _ a=>⟨a.val+2,by omega⟩

def actualFirstTagEmbedding432 : ActualReferenceTag M↪NativeSite M.val×Fin 6 where
  toFun q:=(actualFirstTagBase432 M q,actualFirstTagCode432 M q)
  inj' :=by
    intro a b h
    have h₁:=congrArg Prod.fst h
    have h₂:=congrArg (fun x=>x.2.val) h
    cases a <;> cases b <;> simp [actualFirstTagBase432,actualFirstTagCode432] at h₁ h₂ ⊢ <;> try omega
    all_goals first | exact h₁ | exact ⟨h₁,Fin.ext (by omega)⟩

theorem actualFirstTagCount432 (S:Finset (NativeSite M.val))(T:Finset (ActualReferenceTag M))
    (hT:∀q∈T,actualFirstTagBase432 M q∈S):
    T.card≤S.card*6:=by
  classical
  let e:=actualFirstTagEmbedding432 M
  have hs:T.map e⊆S.product (Finset.univ:Finset (Fin 6)):=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hx
    exact Finset.mem_product.mpr ⟨hT q hq,Finset.mem_univ _⟩
  calc
    _=(T.map e).card:=(Finset.card_map e).symm
    _≤_:=Finset.card_le_card hs
    _=_:=by simp

theorem actualFirstGeneratedFrozenCount432
    (hL:0<L)(hNM:N.val=L*M.val)(b:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤4)
    (frozen:Finset (Paper.Lattice (N*2)×Fin 4)):
    (generatedFrozenRows sites r o frozen
      (fun e=>compoundNativeParent N M L cutN e.1)).card≤
      (4*(2*b+1)^4*((2*L)^4*4))*nativeOwnerCount sites r o:=by
  classical
  let fsite:Paper.Lattice (N*2)×Fin 4→NativeSite M.val:=
    fun e=>compoundNativeParent N M L cutN e.1
  have h:=actualFirstOwnerRawLinkFiberCount432 N M L cutN hL hNM
    (actualOwnerBallUnion sites r o b)
    (generatedFrozenRows sites r o frozen fsite)
    (fun e he=>actualFrozenRepresentativeNearOwnerBall sites r o b hb frozen fsite e he)
  have hc:=Nat.mul_le_mul_right ((2*L)^4*4)
    (actualOwnerBallUnionCount sites r o b 4 hi)
  exact h.trans (hc.trans_eq (by ring))

theorem actualFirstGeneratedDetCount432
    (hL:0<L)(hNM:N.val=L*M.val)(hr:0≤r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤4)
    (anchors:(Paper.Lattice (N*2)×Fin 4)→Finset (NativeSite M.val))
    (hRep:∀e x,x∈anchors e→dist (compoundNativeParent N M L cutN e.1) x≤38*r):
    (generatedDetRows sites r o anchors).card≤
      (4*(2*b+1)^4*((2*L)^4*4))*nativeOwnerCount sites r o:=by
  classical
  have h:=actualFirstOwnerRawLinkFiberCount432 N M L cutN hL hNM
    (actualOwnerBallUnion sites r o b)
    (generatedDetRows sites r o anchors)
    (fun e he=>actualRepresentativeNearOwnerBall sites r hr o b hb
      (fun _=>.pairedWindowLog) anchors
      (fun e=>compoundNativeParent N M L cutN e.1) hRep e he)
  have hc:=Nat.mul_le_mul_right ((2*L)^4*4)
    (actualOwnerBallUnionCount sites r o b 4 hi)
  exact h.trans (hc.trans_eq (by ring))

theorem actualFirstGeneratedTagCount432
    (hr:0≤r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤4)
    (anchors:ActualReferenceTag M→Finset (NativeSite M.val))
    (hRep:∀e x,x∈anchors e→dist (actualFirstTagBase432 M e) x≤38*r):
    (generatedLikelihoodRows sites r o anchors).card≤
      (4*(2*b+1)^4*6)*nativeOwnerCount sites r o:=by
  classical
  have h:=actualFirstTagCount432 M (actualOwnerBallUnion sites r o b)
    (generatedLikelihoodRows sites r o anchors)
    (fun e he=>actualRepresentativeNearOwnerBall sites r hr o b hb
      (fun _=>.likelihood) anchors (actualFirstTagBase432 M) hRep e he)
  have hc:=Nat.mul_le_mul_right 6 (actualOwnerBallUnionCount sites r o b 4 hi)
  exact h.trans (hc.trans_eq (by ring))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstGeneratedFrozenCount432
#print axioms Step17Source.Occupied.HardTwo.actualFirstGeneratedDetCount432
#print axioms Step17Source.Occupied.HardTwo.actualFirstGeneratedTagCount432
