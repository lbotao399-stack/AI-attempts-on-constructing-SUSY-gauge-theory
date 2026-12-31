import Step05ActualFirstAnnularPhysicalRowCounts432
import Step05ActualFirstTypedOwnerAncillaryAssembly432

/-! Exact physical F/B/C roster counts on the same actual first
selected Input and true owner annular mask. Injection is the original
registered physical roster, not arbitrary repeated channel rows. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualOwnerEnergyBinding851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {F B C K Flag H:Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
  [DecidableEq B][DecidableEq Flag][Fintype H][Fintype Flag]
variable (cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (h0:H)(flag:Flag→NativeSite M.val)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
variable (r:ℝ)
local notation "SITES" => firstGeneratedSeedSites N M L cutFine cutN X h0 flag Sf Sn Bad
variable (o:originalFullSeedComponent851 SITES r)
local notation "OUTER" => outerOwner (actualInnerUnionMask SITES r o) (nativeFullH200Mask SITES r o)

theorem actualFirstTypedAnnularRowCounts432 (hL:0<L)(hNM:N.val=L*M.val)
    (hr:0≤r)(b:ℕ)(hb:500*r≤(b:ℝ))(h:H)
    (hFine:Function.Injective (componentFineFace N M cutFine X h))
    (hNoise:Function.Injective (fun p:B=>(toNativeSite ((X h).bond p).1,((X h).bond p).2)))
    (hCoarse:Function.Injective (fun p:C=>(toNativeSite ((X h).cx p),(X h).cμ p,(X h).cν p))):
    (rawOwned OUTER (fun p=>firstFineAnchor N M L cutN (componentFineFace N M cutFine X h p))).card≤
      (4*(2*b+1)^4*((2*L)^4*16))*nativeOwnerCount SITES r o ∧
    (rawOwned OUTER (fun p:B=>toNativeSite ((X h).bond p).1)).card≤
      (4*(2*b+1)^4*4)*nativeOwnerCount SITES r o ∧
    (rawOwned OUTER (fun p:C=>toNativeSite ((X h).cx p))).card≤
      (4*(2*b+1)^4*16)*nativeOwnerCount SITES r o:=by
  classical
  have hi:∀s,(SITES s).card≤4:=
    actualFirstGeneratedSeedSitesCard432 N M L cutFine cutN X h0 flag Sf Sn Bad
  let f:F↪Face (N*2):=⟨componentFineFace N M cutFine X h,hFine⟩
  let q:B↪NativeSite M.val×Fin 4:=
    ⟨fun p=>(toNativeSite ((X h).bond p).1,((X h).bond p).2),hNoise⟩
  let c:C↪NativeSite M.val×(Fin 4×Fin 4):=
    ⟨fun p=>(toNativeSite ((X h).cx p),(X h).cμ p,(X h).cν p),hCoarse⟩
  refine ⟨?_,?_,?_⟩
  · exact actualFirstAnnularFineLabelsCount432 N M L cutN SITES r o f hL hNM hr b hb hi
  · simpa [q] using actualFirstAnnularOutputLabelsCount432 M SITES r o q hr b hb hi
  · simpa [c] using actualFirstAnnularOutputLabelsCount432 M SITES r o c hr b hb hi

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstTypedAnnularRowCounts432
