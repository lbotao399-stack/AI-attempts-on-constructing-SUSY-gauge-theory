import ActualOldRawRootedFrameSignedMove432

/-! Actual original straight connector on the SAME two
chosen endpoint frames and true physical length-L path.
Reversal swaps actual patch members and inverts the
transport. These exact source equations are the previous
rooted-frame geometry and signed path proofs, not new
numeric Q samples. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G G':RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U U':Config n)(a a':Site m→TagA)(e e':Link m)(E:TagB≃TagB)
variable (A B:SU2)(gL gR:TagB→SU2)
local notation "hL"=>fun k=>rawSelectedFrame432 G U a e.1 (G.sampleLeft e k)
local notation "hR"=>fun k=>rawSelectedFrame432 G U a (advance e.1 e.2) (G.sampleRight e k)
local notation "line"=>fun k=>signedTransport U (G.site e.1 (G.sampleLeft e k)) (List.replicate G.L (.inl e.2))
local notation "hL'"=>fun k=>rawSelectedFrame432 G' U' a' e'.1 (G'.sampleLeft e' (E k))
local notation "hR'"=>fun k=>rawSelectedFrame432 G' U' a' (advance e'.1 e'.2) (G'.sampleRight e' (E k))
local notation "line'"=>fun k=>signedTransport U' (G'.site e'.1 (G'.sampleLeft e' (E k))) (List.replicate G'.L (.inl e'.2))

theorem actualOldRawConnectorForwardPhysical432
    (hLeft:∀k,hL' k=A*hL k*(gL k)⁻¹)
    (hRight:∀k,hR' k=B*hR k*(gR k)⁻¹)
    (hLine:∀k,line' k=gL k*line k*(gR k)⁻¹)(k:TagB):
    rawConnector432 G' U' a' e' (E k)=
      actualOldRawConnectorMove432 A B false (rawConnector432 G U a e k):=by
  unfold rawConnector432
  change hL' k*line' k*(hR' k)⁻¹=A*(hL k*line k*(hR k)⁻¹)*B⁻¹
  rw [hLeft,hRight,hLine]
  group

theorem actualOldRawConnectorReversedPhysical432
    (hLeft:∀k,hL' k=B*hR k*(gR k)⁻¹)
    (hRight:∀k,hR' k=A*hL k*(gL k)⁻¹)
    (hLine:∀k,line' k=gR k*(line k)⁻¹*(gL k)⁻¹)(k:TagB):
    rawConnector432 G' U' a' e' (E k)=
      actualOldRawConnectorMove432 A B true (rawConnector432 G U a e k):=by
  unfold rawConnector432
  change hL' k*line' k*(hR' k)⁻¹=B*(hL k*line k*(hR k)⁻¹)⁻¹*A⁻¹
  rw [hLeft,hRight,hLine]
  group

end
end XuGap.ActualOldReverseRawTaggedPredictor432
