import ActualOldLocalSelectedOwnerUnion432
import ActualOldLocalSelectedAssignmentPreSum432
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
 ActualRecordPathAssignments851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b1LocalUnionOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)
local notation "rare"=>fun z:ι→ℝ=>∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
theorem actualLocalSelectedSignedPayloadUnion432
    (hr:0≤G.r)(hdiam:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (out:Finset Out)(z:ι→ℝ):
    actualLocalSelectedSignedPayload432 G V W Owners β ratio score e R out z=
      originalFullSelectedActualPayload851 (actualOldLocalSelectedSites432 G.sites G.r Owners) G.r G.kind G.anchors
        (actualMandatoryValue G V β)
        (actualOldLocalSelectedFrozen432 G.sites G.r Owners G.frozen G.fsite)
        (actualFrozenValue V) ratio (actualClippedWickValue {W with out:=out} rare) score z:=by
  classical
  unfold actualLocalSelectedSignedPayload432 actualLocalAssignmentOwnerProduct432
    originalFullSelectedActualPayload851
  rw [actualOldLocalSelectedOwnerProduct432 G.sites G.r Owners hr G.kind G.anchors hdiam
    G.frozen G.fsite (fun l=>actualMandatoryValue G V β l z) (fun l=>actualFrozenValue V l z)]

theorem actualLocalSelectedAssignmentPayloadUnion432
    (hr:0≤G.r)(hdiam:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (out:Finset Out)(d:ActualSelectedSlotAssignment432 W)(z:ι→ℝ):
    actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R out d z=
      originalFullSelectedActualPayload851 (actualOldLocalSelectedSites432 G.sites G.r Owners) G.r G.kind G.anchors
        (actualMandatoryValue G V β)
        (actualOldLocalSelectedFrozen432 G.sites G.r Owners G.frozen G.fsite)
        (actualFrozenValue V) ratio
        (fun z=>actualClippedWickAssignmentValue432 W rare z out d) score z:=by
  classical
  unfold actualLocalSelectedAssignmentPayload432 actualLocalAssignmentOwnerProduct432
    originalFullSelectedActualPayload851
  rw [actualOldLocalSelectedOwnerProduct432 G.sites G.r Owners hr G.kind G.anchors hdiam
    G.frozen G.fsite (fun l=>actualMandatoryValue G V β l z) (fun l=>actualFrozenValue V l z)]
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedSignedPayloadUnion432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentPayloadUnion432
