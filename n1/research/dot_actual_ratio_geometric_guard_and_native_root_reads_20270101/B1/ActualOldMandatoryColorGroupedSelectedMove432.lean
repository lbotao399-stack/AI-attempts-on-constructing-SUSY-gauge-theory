import ActualOldPhysicalMandatoryColorBlockMove432

/-! Actual selected owner's complete mandatory occurrence
type is partitioned into original scalar-invariant
occurrences and whole true color-block occurrences.
This is the correct product-level covariance receiver,
not individual affine color square covariance. Exact
physical block membership/owner/mask receipts remain
named. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851 MeasureTheory
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι]
variable (G G':ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V V':ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
local instance : DecidableEq (originalFullSeedComponent851 G'.sites G'.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (Owners':Finset (originalFullSeedComponent851 G'.sites G'.r))
local notation "Mand" o=>originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o
local notation "Mand'" o=>originalFullMandatoryQueries851 G'.sites G'.r G'.kind G'.anchors o
local notation "Frozen" o=>originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o
local notation "Frozen'" o=>originalFullFrozenFor851 G'.sites G'.r G'.frozen G'.fsite o
variable (σ:ℂ→+*ℂ)(β β':ℂ)(move:(ι→ℝ)→(ι→ℝ))
variable (p:↥Owners≃↥Owners')
variable (Single Block:↥Owners→Type)
variable [∀o,Fintype (Single o)][∀o,Fintype (Block o)]
variable (part:∀o:↥Owners,↥(Mand o.val)≃(Single o)⊕((Block o)×Fin 3))
variable (part':∀o:↥Owners,↥(Mand' (p o).val)≃(Single o)⊕((Block o)×Fin 3))
local notation "m" o q z=>actualMandatoryValue G V β ((part o).symm q).val z
local notation "m'" o q z=>actualMandatoryValue G' V' β' ((part' o).symm q).val (move z)
variable (hSingle:∀o:↥Owners,∀k:Single o,∀z,m' o (.inl k) z=σ(m o (.inl k) z))
variable (hBlock:∀o:↥Owners,∀k:Block o,∀z,
  (∏c:Fin 3,m' o (.inr (k,c)) z)=σ(∏c:Fin 3,m o (.inr (k,c)) z))
variable (eF:∀o:↥Owners,↥(Frozen o.val)≃↥(Frozen' (p o).val))
variable (hF:∀o:↥Owners,∀l:↥(Frozen o.val),∀z,
  actualFrozenValue V' (eF o l).val (move z)=σ(actualFrozenValue V l.val z))

theorem actualOldMandatoryGroupedProductMove432(o:↥Owners)(z:ι→ℝ):
    (∏l∈Mand' (p o).val,actualMandatoryValue G' V' β' l (move z))=
      σ(∏l∈Mand o.val,actualMandatoryValue G V β l z):=by
  classical
  rw [←Finset.prod_attach,←Finset.prod_attach]
  rw [←(part' o).symm.prod_comp,←(part o).symm.prod_comp]
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type,map_mul,map_prod,map_prod]
  congr 1
  · exact Finset.prod_congr rfl (fun k _=>hSingle o k z)
  · exact Finset.prod_congr rfl (fun k _=>hBlock o k z)

theorem actualOldReverseGroupedSelectedOwnerFactorMove432(o:↥Owners)(z:ι→ℝ):
    actualOldReverseSelectedOwnerFactor432 G' V' β' (p o).val (move z)=
      σ(actualOldReverseSelectedOwnerFactor432 G V β o.val z):=by
  classical
  unfold actualOldReverseSelectedOwnerFactor432
  rw [map_mul,actualOldMandatoryGroupedProductMove432 G G' V V' Owners Owners' σ β β' move p
    Single Block part part' hSingle hBlock]
  congr 1
  rw [←Finset.prod_attach,←Finset.prod_attach,map_prod,←(eF o).prod_comp]
  exact Finset.prod_congr rfl (fun l _=>hF o l z)

variable (ratio ratio':γ→(ι→ℝ)→ℂ)(base base' score score':(ι→ℝ)→ℂ)
variable (hR:∀z,(∏j,ratio' j (move z))=σ(∏j,ratio j z))
variable (hB:∀z,base' (move z)=σ(base z))
variable (hS:∀z,score' (move z)=σ(score z))

/-- Ratio also enters as its actual complete selected product.
A per-label covariance receipt is sufficient but not
necessary (complete genuine tensor blocks may regroup it).
No silent regrouping of a selected finite roster. -/
theorem actualOldReverseGroupedSelectedScalarMove432(z:ι→ℝ):
    actualOldReverseLocalOwnerScalarWeight432 G' V' Owners' β' ratio' base' score' (move z)=
      σ(actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio base score z):=by
  classical
  unfold actualOldReverseLocalOwnerScalarWeight432
  rw [hB,hS,hR,map_mul,map_mul,map_mul,map_prod]
  congr 1
  congr 1
  congr 1
  rw [←Finset.prod_attach,←Finset.prod_attach,←p.prod_comp]
  exact Finset.prod_congr rfl (fun o _=>
    actualOldReverseGroupedSelectedOwnerFactorMove432 G G' V V' Owners Owners' σ β β' move p
      Single Block part part' hSingle hBlock eF hF o z)

end
end XuGap.ActualGeneratedComponentIntegrated851
