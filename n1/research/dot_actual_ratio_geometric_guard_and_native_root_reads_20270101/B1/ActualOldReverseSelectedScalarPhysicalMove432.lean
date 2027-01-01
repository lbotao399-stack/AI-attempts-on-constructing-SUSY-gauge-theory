import ActualOldReverseLocalOwnerScalarWeight432
import ActualOldHeldUsedOrthogonalFockRead432

/-! Exact selected actual reverse scalar transport by true
complete physical owner/query/frozen/ratio occurrence
bijections. No factor inferred invariant solely from its
anchor. Actual numerical factor equality on its moved
physical source is required for each one. Source-only. -/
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
variable (eM:∀o:↥Owners,↥(Mand o.val)≃↥(Mand' (p o).val))
variable (eF:∀o:↥Owners,↥(Frozen o.val)≃↥(Frozen' (p o).val))
variable (hM:∀o:↥Owners,∀l:↥(Mand o.val),∀z,
  actualMandatoryValue G' V' β' (eM o l).val (move z)=
    σ(actualMandatoryValue G V β l.val z))
variable (hF:∀o:↥Owners,∀l:↥(Frozen o.val),∀z,
  actualFrozenValue V' (eF o l).val (move z)=σ(actualFrozenValue V l.val z))

theorem actualOldReverseSelectedOwnerFactorMove432(o:↥Owners)(z:ι→ℝ):
    actualOldReverseSelectedOwnerFactor432 G' V' β' (p o).val (move z)=
      σ(actualOldReverseSelectedOwnerFactor432 G V β o.val z):=by
  classical
  unfold actualOldReverseSelectedOwnerFactor432
  rw [map_mul]
  congr 1
  · rw [←Finset.prod_attach,←Finset.prod_attach,map_prod]
    rw [←(eM o).prod_comp]
    apply Finset.prod_congr rfl
    intro l _
    exact hM o l z
  · rw [←Finset.prod_attach,←Finset.prod_attach,map_prod]
    rw [←(eF o).prod_comp]
    apply Finset.prod_congr rfl
    intro l _
    exact hF o l z

variable (eR:γ≃γ)
variable (ratio ratio':γ→(ι→ℝ)→ℂ)(base base' score score':(ι→ℝ)→ℂ)
variable (hR:∀j z,ratio' (eR j) (move z)=σ(ratio j z))
variable (hB:∀z,base' (move z)=σ(base z))
variable (hS:∀z,score' (move z)=σ(score z))

/-- Entire same actual local Γ numerical Weight. Each
owner generator/frozen factor and actual current ratio/
nonratio/score once; prior-specific rare amplitudes are
not inserted in this common product. -/
theorem actualOldReverseSelectedScalarPhysicalMove432(z:ι→ℝ):
    actualOldReverseLocalOwnerScalarWeight432 G' V' Owners' β' ratio' base' score' (move z)=
      σ(actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio base score z):=by
  classical
  unfold actualOldReverseLocalOwnerScalarWeight432
  rw [hB,hS,map_mul,map_mul,map_mul,map_prod,map_prod]
  congr 1
  congr 1
  congr 1
  · rw [←Finset.prod_attach,←Finset.prod_attach,←p.prod_comp]
    apply Finset.prod_congr rfl
    intro o _
    exact actualOldReverseSelectedOwnerFactorMove432 G G' V V' Owners Owners' σ β β'
      move p eM eF hM hF o z
  · rw [←eR.prod_comp]
    exact Finset.prod_congr rfl fun j _=>hR j z

end
end XuGap.ActualGeneratedComponentIntegrated851
