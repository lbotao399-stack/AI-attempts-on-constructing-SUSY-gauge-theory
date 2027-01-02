import ActualOldNativePacketRawPredictorLikelihoodReadEq432
import ActualOldNativePacketFlagFaceRadiusReadEq432
import ActualOldNativeOwnerProfileValueCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432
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
-- Original five mandatory profile read families. Suppressed/inactive test
-- keys remain complete physical reads. Noise uses true original raw Q.
def actualOldNativeOwnerProfilePacket432:ActualOldOwnerProfileKey432 (RegisteredFace n) (Link m) n→ActualOldCurrentReadPacket432 n m I
  | .inl p=>{raw:=actualOldRegisteredFaceReads432 p}
  | .inr (.inl b)=>actualOldCurrentReadPacketUnion432
      (actualOldNativeRawPredictorBondPacket432 G b) {held:={b}}
  | .inr (.inr (.inl x))=>{raw:=actualOldIncomingFlagCompleteReads432 x}
  | .inr (.inr (.inr (.inl e)))=>{raw:={e}}
  | .inr (.inr (.inr (.inr e)))=>{raw:={e}}

variable (w:Windows I (Link n×Fin 3)) (P:Key→ActualOldCurrentReadPacket432 n m I)
variable (A:Rows (Link n×Fin 3) R) (g:ℝ) (Ubar UF:Config n) (frozen:Link n→Bool)
variable (a:Site m→TagA) (b:Link m→TagB) (hδ:G.δQ≤1)
local notation "Used" => actualOldNativeAllPacketUsed432 w P
variable (z z':actualOldNativeAllPacketUsed432 w P→ℝ) (unused unused':I→ℝ) (k:Key)
local notation "Uheld" => actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z unused)
local notation "Vheld" => actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z' unused')
variable (hRead:∀i:actualOldComponentCoordinates432 w (P k).raw (P k).z,
      z (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P k i))
variable {C K:Type}
variable (X : @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
-- These three geometry equations are rfl in the literal registeredOrdinaryInput;
-- no equality of numeric row values or independently reconstructed Q.
variable (hfx:∀p:RegisteredFace n,X.fx p=p.1) (hfμ:∀p:RegisteredFace n,X.fμ p=orderedFaceAxis p.2 0)
variable (hfν:∀p:RegisteredFace n,X.fν p=orderedFaceAxis p.2 1)
variable (χ rho:ℝ→ℝ) (δ W cchart tIn:ℝ)
variable (Sf:Finset (RegisteredFace n)) (Sn:Finset (Link m)) (covered:Site n→Bool) (active:Link n→Bool)
local notation "XU" => ({X with U:=Uheld,Q:=rawPredictor432 G Uheld a b hδ})
local notation "XV" => ({X with U:=Vheld,Q:=rawPredictor432 G Vheld a b hδ})
local notation "radU" => actualOldNativePacketHeldProfileRadius432 w A g (actualHeldCompletion Used z unused)
local notation "radV" => actualOldNativePacketHeldProfileRadius432 w A g (actualHeldCompletion Used z' unused')
include hRead hfx hfμ hfν in
theorem actualOldNativePacketOwnerProfileReadEq432(p:ActualOldOwnerProfileKey432 (RegisteredFace n) (Link m) n)
    (hRaw:(actualOldNativeOwnerProfilePacket432 (I:=I) G p).raw⊆(P k).raw):
    actualOldOwnerProfileValue432 XU χ rho δ W cchart Sf Sn covered
      (actualOldIncomingFlagBad432 Uheld tIn) active radU p=
    actualOldOwnerProfileValue432 XV χ rho δ W cchart Sf Sn covered
      (actualOldIncomingFlagBad432 Vheld tIn) active radV p:=by
  apply actualOldNativeOwnerProfileValueReadEq432
  · rfl
  · rcases p with p|q|x|e|e
    · change (XU).fineGroup p=(XV).fineGroup p
      unfold Input.fineGroup
      simp only [hfx,hfμ,hfν]
      exact actualOldNativePacketRegisteredFaceReadEq432 w P A g Ubar UF frozen z z' unused unused' k hRead p hRaw
    · change X.V (X.bond q)*(rawPredictor432 G Uheld a b hδ q)⁻¹=
        X.V (X.bond q)*(rawPredictor432 G Vheld a b hδ q)⁻¹
      rw [actualOldNativePacketRawPredictorBondReadEq432 G w P A g Ubar UF frozen a b hδ z z' unused unused' k hRead q
        (fun l hl=>hRaw (Finset.mem_union_left _ hl))]
    · exact actualOldNativePacketIncomingFlagReadEq432 w P A g Ubar UF frozen z z' unused unused' k hRead tIn x hRaw
    · exact actualOldNativePacketHeldProfileRadiusReadEq432 w P A g z z' unused unused' k hRead e (hRaw (by simp [actualOldNativeOwnerProfilePacket432]))
    · exact actualOldNativePacketHeldProfileRadiusReadEq432 w P A g z z' unused unused' k hRead e (hRaw (by simp [actualOldNativeOwnerProfilePacket432]))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketOwnerProfileReadEq432
