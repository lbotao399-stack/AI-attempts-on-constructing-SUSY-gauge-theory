import Step05ActualChronologicalCommonSelectedDelta432

/-! Original true owner magnitude reserve for actual delta-live
on the SAME unmarked physical scalar. Uses existing original
owner/packet proof with actual hNum/hMag, not an ad hoc SeedCap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators Matrix ENNReal
variable {ι γ κ χ:Type}[Fintype ι][DecidableEq ι][Fintype γ][Fintype κ][Fintype χ]
local notation "Z" => (ι→ℝ)
variable {N M:ℕ+}
variable (D SLog:PathMatrix (Slot M) (Slot M))
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀p q:Slot M,Fintype (D.Path p q):=D.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:Slot M,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old OwnerKey K0 Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq OwnerKey][DecidableEq K0][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset OwnerKey)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (rawP rawM:Z→Paper.Grassmann N)(oldP oldM:Z→InheritedPhysicalExt N)
variable (compP compM:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Op:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
variable (Cp:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
variable (oP oM:Z→∀i j,Op.Path i j→ℂ)(cP cM:Z→∀i j,Cp.Path i j→ℂ)
variable (dP dM:Z→∀i j,D.Path i j→ℂ)(sP sM:Z→∀i j,SLog.Path i j→ℂ)

variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))


theorem actualChronologicalSelectedDeltaOwnerReserve432
    (hr:0≤G.r)(hdia:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (hfroz:∀l∈G.frozen,∃s,G.fsite l∈originalFullSeedHalo851 G.sites G.r s)
    (h u:ℝ)(hu:0≤u)(β:ℂ)(hβ:0≤β.re)(c0 t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (Mres:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤Mres owner)
    (hN:∀owner,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀j,0≤G.w j)(hsum:∑j,G.w j=1)
    (hNoInner:∀owner j p,actualInnerUnionMask G.sites G.r owner (G.affine j p)=true→G.selected j p=false)
    (z:Z)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0 B0 PW:ℝ)(hP0:0≤P0)(hB0:0≤B0)(hPW:0≤PW)
    (hPacket:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→
      letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
      packet≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),Mres owner)
    (hNum:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→∀owner,GeneratedOwnerNumerics G.sites G.r owner
      G.fine G.noise G.coarse G.compl G.affine (V.rows z) G.w G.selected (V.cur z) (V.mean z)
      β G.frozen G.fsite (V.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
      (V.detLog z) (V.likelihood z) (V.profile z) c0 t)
    (hMag:∀live:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z,∀owner,
      c0*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*Mres owner≤
        (hNum live owner).E-(hNum live owner).L)
    (hratio:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→∀g,‖ratio g z‖≤F0 g)
    (hscore:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→‖score z‖≤P0)
    (hDelta:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→u*actualExteriorL1
      (actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        (rawP z) (oldP z) (compP z) Op Cp (oP z) (cP z) (dP z) (sP z) h-
       actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        (rawM z) (oldM z) (compM z) Op Cp (oM z) (cM z) (dM z) (sM z) h)≤B0*PW):
    Real.exp (lam*packet)*(u*actualExteriorL1
      (actualChronologicalCommonSelectedDelta432 D SLog mult L cutN Bset Kset O read c
       rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
       h β ratio score e R z))≤
       Real.exp (-(β.re*c0*t^2/2)*(Fintype.card Seed:ℝ))*(∏g,F0 g)*B0*(P0*PW):=by
  classical
  apply actualChronologicalCommonSelectedDelta_cap432 D SLog mult L cutN Bset Kset O read c
    rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
    h u β ratio score e R z hu lam packet
    (Real.exp (-(β.re*c0*t^2/2)*(Fintype.card Seed:ℝ))) B0 PW P0 F0
    (Real.exp_nonneg _) hF0 hB0 hPW hP0
  · intro live
    have hown:=actualFullMandatoryMagnitudeReserve G V hr β hβ c0 t μ lam packet ht hμ hlam hλ
      Mres hM hN (hPacket live) hw hsum hNoInner z (hNum live) (hMag live)
    rw [←originalFullMandatoryGeneratorProduct851 G.sites G.r hr G.kind G.anchors hdia
      (fun l=>actualMandatoryValue G V β l z),
      ←originalFullFrozenGeneratorProduct851 G.sites G.r G.frozen G.fsite hfroz
      (fun l=>actualFrozenValue V l z),←Finset.prod_mul_distrib]
    exact hown
  · exact hratio
  · exact hscore
  · exact hDelta

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualChronologicalSelectedDeltaOwnerReserve432
