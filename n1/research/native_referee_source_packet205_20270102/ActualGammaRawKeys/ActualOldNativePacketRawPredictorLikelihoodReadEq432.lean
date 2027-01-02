import ActualOldNativeRawFullBondLikelihoodReadLocal432
import ActualOldNativePacketHeldRawAndExplicitZReadEq432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
def actualOldNativeRawPredictorBondPacket432 (e:Link m):ActualOldCurrentReadPacket432 n m I:=
  {raw:=actualOldNativeRawFullBondReads432 G e,
   siteTags:={e.1,advance e.1 e.2},bondTags:={e}}
def actualOldNativeRawLikelihoodKeyPacket432 (q:ActualOldNativeReverseLikelihoodKey432 m):ActualOldCurrentReadPacket432 n m I:=
  let x:=fromNativeSite q.1
  match q.2 with
  | none=>{raw:=actualOldNativeRawFullLikelihoodKeyReads432 G q,siteTags:={x}}
  | some j=>{raw:=actualOldNativeRawFullLikelihoodKeyReads432 G q,siteTags:={x,advance x j},bondTags:={(x,j)}}

theorem actualOldNativeRawLikelihoodKeyPacketRaw432(q:ActualOldNativeReverseLikelihoodKey432 m):
    (actualOldNativeRawLikelihoodKeyPacket432 (I:=I) G q).raw=
      actualOldNativeRawFullLikelihoodKeyReads432 G q:=by
  unfold actualOldNativeRawLikelihoodKeyPacket432
  split <;> rfl

variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable (A:Rows (Link n×Fin 3) R)(g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
variable (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
local notation "Used"=>actualOldNativeAllPacketUsed432 w P
variable (z z':actualOldNativeAllPacketUsed432 w P→ℝ)(unused unused':I→ℝ)(k:Key)
local notation "U" => actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z unused)
local notation "V" => actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z' unused')
variable (hRead:∀i:actualOldComponentCoordinates432 w (P k).raw (P k).z,
      z (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P k i))

def actualOldNativePacketRawPredictorBondReadEq432(e:Link m)
    (hRaw:(actualOldNativeRawPredictorBondPacket432 (I:=I) G e).raw⊆(P k).raw):=
  actualOldNativeRawFullPredictorLocal432 G U V a b hδ e
    (fun l hl=>actualOldNativePacketHeldRawReadEq432 w P A g Ubar UF frozen z z' unused unused' k hRead l (hRaw hl))

def actualOldNativePacketRawLikelihoodKeyReadEq432(q:ActualOldNativeReverseLikelihoodKey432 m)
    (hRaw:(actualOldNativeRawLikelihoodKeyPacket432 (I:=I) G q).raw⊆(P k).raw):=
  actualOldNativeRawFullLikelihoodKeyLocal432 G U V a b q
    (fun l hl=>actualOldNativePacketHeldRawReadEq432 w P A g Ubar UF frozen z z' unused unused' k hRead l
      (hRaw (by rw [actualOldNativeRawLikelihoodKeyPacketRaw432];exact hl)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLikelihoodKeyPacketRaw432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketRawPredictorBondReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketRawLikelihoodKeyReadEq432
