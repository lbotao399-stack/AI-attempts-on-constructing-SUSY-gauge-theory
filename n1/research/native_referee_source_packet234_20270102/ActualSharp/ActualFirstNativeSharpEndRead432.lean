import ActualOldNativePhysicalWickTransportAgreement432
import ActualOldNativeFirstPhysicalSharpCoeffMeasurable432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
variable (readX:Link n→List Read)(U V:Config n)(hX:∀e,(∀r∈readX e,agree r)→U e=V e)
def actualFirstNativeFreeParticleRead432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (cut:NativeSite n)(a:ℝ):
    ActualCountablePathReadAgreement432
      (actualOldNativeFreeParticleEndBank432 W L hW hL hn U cut readX a)
      (actualOldNativeFreeParticleEndBank432 W L hW hL hn V cut readX a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j d hp:=by
    let x:=fineCenter L hL hn i.1
    let p:=canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true)
    have ht:signedTransport U x p=signedTransport V x p:=by
      apply actualTransportReads
      intro l hl
      apply hX
      intro r hr
      exact hp r (List.mem_flatMap.mpr ⟨l,hl,hr⟩)
    simp only [actualOldNativeFreeParticleEndBank432,Equiv.refl_apply]
    change (if endSigned x p=j.1 then _ • actualOldNativeAdjointBlock432 (signedTransport U x p) else 0)=
      (if endSigned x p=j.1 then _ • actualOldNativeAdjointBlock432 (signedTransport V x p) else 0)
    rw [ht]
def actualFirstNativeFreeHoleRead432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (cut:NativeSite n)(a:ℝ):
    ActualCountablePathReadAgreement432
      (actualOldNativeFreeHoleEndBank432 W L hW hL hn U cut readX a)
      (actualOldNativeFreeHoleEndBank432 W L hW hL hn V cut readX a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j d hp:=by
    let p:=canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false)
    have ht:signedTransport U i.1 p=signedTransport V i.1 p:=by
      apply actualTransportReads
      intro l hl
      apply hX
      intro r hr
      exact hp r (List.mem_flatMap.mpr ⟨l,hl,hr⟩)
    simp only [actualOldNativeFreeHoleEndBank432,Equiv.refl_apply]
    change (if endSigned i.1 p=fineCenter L hL hn j.1 then _ • actualOldNativeAdjointBlock432 (signedTransport U i.1 p) else 0)=
      (if endSigned i.1 p=fineCenter L hL hn j.1 then _ • actualOldNativeAdjointBlock432 (signedTransport V i.1 p) else 0)
    rw [ht]

def actualFirstNativeGroupedEndRead432{I J:Type}
    {raw raw' flat:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 raw raw' agree)
    (hp:∀i j,raw.Path i j≃flat.Path i j)(hq:∀i j,raw'.Path i j≃flat.Path i j)
    (hc:∀i j p,hq i j (h.shape i j p)=hp i j p)
    (site:I→Site n)(a:ℝ):
    ActualCountablePathReadAgreement432
      (actualOldNativeGroupedEndDifference432 raw flat hp site U readX a)
      (actualOldNativeGroupedEndDifference432 raw' flat hq site V readX a) agree where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads i j p:=by
    change raw.reads i j p++_ = raw'.reads i j (h.shape i j p)++_
    rw [h.sameReads,h.sameLift] <;> rfl
  sameWeight i j p:=by
    change raw.weight i j p * _=raw'.weight i j (h.shape i j p)*_
    rw [h.sameWeight,h.sameLift] <;> rfl
  coefficient i j p hr:=by
    let route:=canonicalRoute (raw.lift i j p)
    have hraw:=h.coefficient i j p (fun r hmem=>hr r (List.mem_append.mpr (Or.inl hmem)))
    have ht:signedTransport U (site i) route=signedTransport V (site i) route:=by
      apply actualTransportReads
      intro e he
      apply hX
      intro r hmem
      exact hr r (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e,he,hmem⟩)))
    have hl:canonicalRoute (raw'.lift i j (h.shape i j p))=route:=by rw [←h.sameLift]
    change raw.coeff i j p-flat.coeff i j (hp i j p)*actualOldNativeAdjointBlock432 (signedTransport U (site i) route)=
      raw'.coeff i j (h.shape i j p)-flat.coeff i j (hq i j (h.shape i j p))*
        actualOldNativeAdjointBlock432 (signedTransport V (site i) (canonicalRoute (raw'.lift i j (h.shape i j p))))
    rw [hraw,hc,hl,ht]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeFreeParticleRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeFreeHoleRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGroupedEndRead432
