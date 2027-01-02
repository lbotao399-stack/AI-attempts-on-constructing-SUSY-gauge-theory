import ActualOldNativeXiFixedDrawHeldW1Values432
import ActualOldFullSelectedAssignmentPayloadMeasurable432
import ActualOldOriginalMandatoryFrozenBorel432
import ActualOldOriginalSixRowsFieldsBorel432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851 MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option quotPrecheck false
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (q:ℕ)[NeZero q]:NeZero (384*q):=⟨by have hq:=NeZero.ne q;omega⟩
variable {n m:ℕ}[NeZero n][NeZero m]
variable {ι:Type}[Fintype ι][DecidableEq ι]
variable [LinearOrder (SignedSlot (Slot m))]



open XuGap.NativeSchwartz XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedMandatorySplit851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.ActualWickPhysicalKey851
variable {Y Seed F B C K A Hc Fr De Tag Pr γ κ Crare:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype Hc][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype κ][Fintype Crare]
variable (G1:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=Hc) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V1:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=Hc) (De:=De) (Tag:=Tag) (Pr:=Pr))

theorem actualOldNativeXiFixedDrawHeldAssignmentPayloadBorel432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)(U:(ι→ℝ)→Config n)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (b:ActualXiPositivePairDraw432 n m H)
    (z0:ι→ℝ)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)
    (hU:Measurable U)(hχ:Measurable χ)
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×Crare↪ι)(Rrare:ℝ)
    (hRows:∀j:Hc,ActualRowsFieldsBorel432 (fun z=>V1.rows z j))
    (hCur:∀j a,Measurable (fun z:ι→ℝ=>V1.cur z j a))
    (hMean:∀j a,Measurable (fun z:ι→ℝ=>V1.mean z j a))
    (hDet:∀d,Measurable (fun z:ι→ℝ=>V1.detLog z d))
    (hLike:∀t,Measurable (fun z:ι→ℝ=>V1.likelihood z t))
    (hProfile:∀p,Measurable (fun z:ι→ℝ=>V1.profile z p))
    (hsg:Measurable V1.sg)(hRatio:∀g,Measurable (ratio g))(hScore:Measurable score):

    let p:=actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b
    let W:=actualOldNativeXiLiteralW1Bank432 L hL hNM (p z0) cutF cutC η K a wave
    let Wt:=fun z=>actualOldNativeXiLiteralW1Bank432 L hL hNM (p z) cutF cutC η K a wave
    let shape:=fun z=>actualOldNativeXiLiteralW1Shape432 L hL hNM (p z0) (p z) cutF cutC η K a wave
    let P:=actualOldNativeResolvedHeldFixedWick432 W Wt shape keep
    let O:=actualOldNativeFixedOpenPath432 P.plus P.J P.Pc P.minus P.P P.Ep P.Eh
    let Cpath:=actualOldNativeFixedPairPath432 P.plus P.J P.Pc P.minus P.P P.M0 P.Mc
    letI : ∀i:Fin Nslot,Fintype (ActualOldNativeOpenOccurrence432 key O i):=fun i=>by
      letI:∀o:SignedSlot (Slot m),Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
      infer_instance
    letI : ∀i:Fin Nslot,∀j:ActualSlots (Slot n),Fintype (ActualOldNativePairOccurrence432 key Cpath i j):=
      fun i j=>Cpath.shape.finite (key i) j
    let W1:=actualOldNativeXiFixedDrawHeldW1Values432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b z0 cutF cutC η K a wave keep key out h
    ∀(d:ActualSelectedSlotAssignment432 W1)(out':Finset (SignedSlot (Slot m))),
      Measurable (actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e Rrare out' d):=by
  intro p W Wt shape P O Cpath W1 d out'
  letI : ∀i:Fin Nslot,Fintype (ActualOldNativeOpenOccurrence432 key O i):=fun i=>by
    letI:∀o:SignedSlot (Slot m),Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
    infer_instance
  letI : ∀i:Fin Nslot,∀j:ActualSlots (Slot n),Fintype (ActualOldNativePairOccurrence432 key Cpath i j):=fun i j=>Cpath.shape.finite (key i) j
  have hW:=actualOldNativeXiFixedDrawHeldW1CoeffBorel432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
    R s V U gf gc tag d0 χ b z0 cutF cutC η K a wave keep key out h hU hχ
  have hMF:=actualOriginalMandatoryFrozenBorel432 G1 V1 β
    (fun j r=>actualRowsRawValueBorel432 (fun z=>V1.rows z j) (hRows j) r)
    hCur hMean hDet hLike hProfile hsg
  exact actualGeneratedSelectedAssignmentPayloadMeasurable432 (O:=ActualOldNativeOpenOccurrence432 key O) (PT:=ActualOldNativePairOccurrence432 key Cpath) G1 V1 W1 β ratio score e Rrare hMF.1 hMF.2 hRatio hScore
    hW.1 hW.2.1 hW.2.2 out' d
#print axioms actualOldNativeXiFixedDrawHeldAssignmentPayloadBorel432
end
end Step17Source.Occupied.Marked
