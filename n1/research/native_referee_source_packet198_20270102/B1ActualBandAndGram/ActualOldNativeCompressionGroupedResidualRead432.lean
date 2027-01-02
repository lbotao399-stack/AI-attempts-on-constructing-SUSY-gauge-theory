import ActualOldNativeCompressionCorrectorPaths432
import ActualCountablePathReadAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedPathStokes948
open ActualCountablePathReadAgreement432
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
local notation "CIdx" => ActualOldNativeSpinCompression432 n m
local instance : DecidableEq CIdx := Classical.decEq _
def actualOldNativeCompressionGroupedResidualRead432
    (F G:ActualOldNativeCompressionRawFlatPaths432 CIdx Read)
    (h:ActualCountablePathReadAgreement432 F.raw G.raw agree)
    (hFlat:∀i j p,F.flat.coeff i j (F.shape i j p)=
      G.flat.coeff i j (G.shape i j (h.shape i j p)))
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)(rm:Link n→List Read)(a:ℝ)
    (hr:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeCompressionGroupedResidual432 F L hL hn U rm a)
      (actualOldNativeCompressionGroupedResidual432 G L hL hn V rm a) agree where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads i j p:=by
    change F.raw.reads i j p++_ = G.raw.reads i j (h.shape i j p)++_
    rw [h.sameReads,h.sameLift] <;> rfl
  sameWeight i j p:=by
    change F.raw.weight i j p*_ = G.raw.weight i j (h.shape i j p)*_
    rw [h.sameWeight,h.sameLift] <;> rfl
  coefficient i j p hp:=by
    let x:=actualOldNativeCompressionFineSite432 L hL hn i
    let route:=canonicalRoute (F.raw.lift i j p)
    have hRaw:=h.coefficient i j p (fun e he=>hp e (List.mem_append.mpr (Or.inl he)))
    have hTrans:signedTransport U x route=signedTransport V x route:=by
      apply actualTransportReads
      intro l hl
      apply hr
      intro e he
      exact hp e (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨l,hl,he⟩)))
    have hLift:canonicalRoute (G.raw.lift i j (h.shape i j p))=route:=by rw [←h.sameLift]
    change F.flat.coeff i j (F.shape i j p)*actualOldNativeAdjointBlock432 (signedTransport U x route)-F.raw.coeff i j p=
      G.flat.coeff i j (G.shape i j (h.shape i j p))*actualOldNativeAdjointBlock432
        (signedTransport V x (canonicalRoute (G.raw.lift i j (h.shape i j p))))-G.raw.coeff i j (h.shape i j p)
    rw [hFlat,hLift,hTrans,hRaw]

def actualOldNativeCompressionCountableInverseRead432
    {A B E F:ActualCountableColorPath CIdx CIdx Read}
    (hA:ActualCountablePathReadAgreement432 A B agree)
    (hE:ActualCountablePathReadAgreement432 E F agree):
    ActualCountablePathReadAgreement432 (actualOldNativeCompressionCountableInverse432 A E)
      (actualOldNativeCompressionCountableInverse432 B F) agree :=
  hA.mul (series (fun _=>1) (pow hE))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionGroupedResidualRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionCountableInverseRead432
