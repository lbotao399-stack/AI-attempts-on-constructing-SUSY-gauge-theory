import ActualOldLocalGaugeStoredTransport432

/-! Literal RawGeo local gauge covariance for the same selected tags.
The complete pair/root/axial lifted paths have their exact endpoints;
the existing actual rooted minimum receiver uses the genuine strict
uniqueness result, and fallback transports by its original tag. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativePathEdit948
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(g:Site N.val→SU2)
local notation "U'" => actualOldLocalGaugeField432 g U

theorem actualOldRawPairEndpointGauge432(y:Site M.val)(i j:I)(o:FrameOrder):
    endSigned (G.site y i) (G.pairPath y i j o)=G.site y j:=by
  change endSigned (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (P.lift i)))
    (actualOrderedLiftRoute o (P.lift j-P.lift i))=
      endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (P.lift j))
  rw [←endSigned_append]
  apply actualSameLiftEnd
  intro k
  rw [signedNet_append,canonicalRoute_net,actualOrderedLiftNet,canonicalRoute_net]
  simp [Pi.sub_apply]

theorem actualOldRawRootEndpointGauge432(y:Site M.val)(i:I)(o:FrameOrder):
    endSigned (G.site y (G.root y)) (G.rootPath y i o)=G.site y i:=by
  change endSigned (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (P.lift P.r0)))
    (actualOrderedLiftRoute o (P.lift i))=
      endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (P.lift i))
  rw [←endSigned_append]
  apply actualSameLiftEnd
  intro k
  rw [signedNet_append,canonicalRoute_net,actualOrderedLiftNet,canonicalRoute_net,P.rootLift]
  simp

theorem actualOldRawAxialEndpointGauge432(y:Site M.val)(a:TagA)(i:I):
    endSigned (G.axialRoot y a) (G.axialPath y a i)=G.site y i:=by
  change endSigned (endSigned (fineCenter step.L step.hL hNM y)
    (canonicalRoute (P.lift (axialDecode y a).1)))
    (actualOrderedLiftRoute (axialDecode y a).2 (P.lift i-P.lift (axialDecode y a).1))=
      endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (P.lift i))
  rw [←endSigned_append]
  apply actualSameLiftEnd
  intro k
  rw [signedNet_append,canonicalRoute_net,actualOrderedLiftNet,canonicalRoute_net]
  simp [Pi.sub_apply]

theorem actualOldRawPairGauge432(y:Site M.val)(i j:I)(o:FrameOrder):
    rawPair432 G U' y i j o=g(G.site y i)*rawPair432 G U y i j o*(g(G.site y j))⁻¹:=by
  unfold rawPair432
  rw [actualOldLocalGaugeTransport432,actualOldRawPairEndpointGauge432]

theorem actualOldRawRootGauge432(y:Site M.val)(i:I)(o:FrameOrder):
    rawRoot432 G U' y i o=g(G.site y (G.root y))*rawRoot432 G U y i o*(g(G.site y i))⁻¹:=by
  unfold rawRoot432
  rw [actualOldLocalGaugeTransport432,actualOldRawRootEndpointGauge432]

theorem actualOldRawAxialGauge432(y:Site M.val)(a:TagA)(i:I):
    rawAxial432 G U' y a i=g(G.site y (G.root y))*rawAxial432 G U y a i*(g(G.site y i))⁻¹:=by
  unfold rawAxial432
  rw [actualOldLocalGaugeTransport432,actualOldRawAxialEndpointGauge432,
      actualOldLocalGaugeTransport432,actualOldRawAxialEndpointGauge432]
  group

theorem actualOldRawSelectedFrameGauge432(y:Site M.val)(a:Site M.val→TagA)(i:I)
    (hUnique:rawSiteOK432 G U' y→∀f:I→SU2,
      f(G.root y)=1→(∀h:I→SU2,totalCost (rawPair432 G U' y)
        (actualOldUniformReference432 FrameOrder) f≤totalCost (rawPair432 G U' y)
        (actualOldUniformReference432 FrameOrder) h)→f=rawRootedMin432 G U' y):
    rawSelectedFrame432 G U' a y i=
      g(G.site y (G.root y))*rawSelectedFrame432 G U a y i*(g(G.site y i))⁻¹:=by
  exact actualOldRawSelectedFrameMove432 G G U U' y y (Equiv.refl I) (Equiv.refl FrameOrder)
    (fun i=>g(G.site y i)) rfl
    (fun i j o=>actualOldRawPairGauge432 T axialDecode member decode δF δQ Cn U g y i j o)
    (fun i o=>actualOldRawRootGauge432 T axialDecode member decode δF δQ Cn U g y i o)
    rfl hUnique (Equiv.refl TagA) a a rfl
    (fun k i=>actualOldRawAxialGauge432 T axialDecode member decode δF δQ Cn U g y k i) i

end
end Step17Source.Occupied.Marked
