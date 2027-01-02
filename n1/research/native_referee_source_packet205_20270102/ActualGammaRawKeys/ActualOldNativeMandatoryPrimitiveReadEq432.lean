import ActualOldNativeAssignmentPrimitiveProduct432
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
  ActualSelectedEnergyRoster851 ActualEnergyOccurrence851 ActualSixPhysicalRows851
  ActualSeedOwnerCardinality851 ActualInnerUnionReserve851 NativeSchwartz
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
 (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H)
  (De:=De) (Tag:=Tag) (Pr:=Pr))
local notation "Mand" => PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K)
  (De:=De) (Tag:=Tag) (Pr:=Pr) G.selected
local notation "Owner" => originalFullSeedComponent851 G.sites G.r
variable (z z':Z)

-- Branchwise numerical facts refer only to the actual selected original
-- energy label and native physical lookup, not whole owner equality.
def actualOldNativeMandatoryPrimitiveInputsAgree432:Mand→Prop
  | .inl l=>match l.val.2 with
    | .inl p=>rawValue (V.rows z l.val.1) p=rawValue (V.rows z' l.val.1) p
    | .inr (.inl p)=>V.cur z l.val.1 p=V.cur z' l.val.1 p
    | .inr (.inr p)=>V.mean z l.val.1 p=V.mean z' l.val.1 p
  | .inr (.inl d)=>V.detLog z d=V.detLog z' d
  | .inr (.inr (.inl t))=>V.likelihood z t=V.likelihood z' t
  | .inr (.inr (.inr p))=>V.profile z p=V.profile z' p

theorem actualOldNativeMandatoryPrimitiveReadEq432(β:ℂ)(l:Mand)
    (h:actualOldNativeMandatoryPrimitiveInputsAgree432 G V z z' l):
    actualMandatoryValue G V β l z=actualMandatoryValue G V β l z':=by
  rcases l with l|d|t|p
  · obtain ⟨⟨h0,p⟩,hp⟩:=l
    rcases p with p|p|p <;>
      simp only [actualOldNativeMandatoryPrimitiveInputsAgree432,actualMandatoryValue,
        physicalMandatoryValue,Sum.elim_inl,Sum.elim_inr,energyValue] at h ⊢ <;> rw [h]
  · change V.detLog z d=V.detLog z' d at h
    exact congrArg Complex.exp h
  · change V.likelihood z t=V.likelihood z' t at h
    exact congrArg (fun x:ℝ=>(x:ℂ)) h
  · exact h

theorem actualOldNativeMandatoryOwnerPrimitiveReadEq432(β:ℂ)(o:Owner)
    (h:∀l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o,
      actualOldNativeMandatoryPrimitiveInputsAgree432 G V z z' l)
    (hsg:V.sg z=V.sg z'):
    ((∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o,actualMandatoryValue G V β l z)*
      (∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o,actualFrozenValue V l z))=
    ((∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o,actualMandatoryValue G V β l z')*
      (∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o,actualFrozenValue V l z')):=by
  have hM:(∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o,actualMandatoryValue G V β l z)=
      ∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o,actualMandatoryValue G V β l z':=by
    apply Finset.prod_congr rfl
    intro l hl
    exact actualOldNativeMandatoryPrimitiveReadEq432 G V z z' β l (h l hl)
  rw [hM]
  simp only [actualFrozenValue,hsg]
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeMandatoryPrimitiveReadEq432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeMandatoryOwnerPrimitiveReadEq432
