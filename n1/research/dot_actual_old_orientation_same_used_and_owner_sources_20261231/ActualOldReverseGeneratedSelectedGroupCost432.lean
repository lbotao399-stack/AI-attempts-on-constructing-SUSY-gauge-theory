import ActualOldSelectedGroupIntegratedRadiusMass432
import ActualOldReverseGeneratedGroupScalarPrice432

/-! Actual old reverse selected one-cs conditional mass: literal physical generated owner scalar weight, same Used and actual common basis. No independent owner/weight value, no forward conditional density, no all-cs duplication. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualGeneratedOwnerData851
open XuGap.ActualInnerUnionReserve851 XuGap.ActualSeedOwnerCardinality851
open Matrix MeasureTheory Finset Set XuGap.NativeSchwartz
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart I RR:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
variable [Fintype I][DecidableEq I][Fintype RR]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads

variable (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark))
variable (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
variable (Vg:Chart→OldInheritedExt432 M.val)(chart:(Used→ℝ)→Chart)
variable (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
variable (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
variable (R0:ℝ)
local notation "GroupPrice" =>
  actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw h p divPrice gPrice wo wp I0 cs0
section Incident
variable {X Seed Fi Bo Co Ke Ai Hh Fr De Tag Pr γ κ χ:Type}
  [PseudoMetricSpace X][Fintype X][Fintype Seed][Fintype Fi][Fintype Bo][Fintype Co][Fintype Ke]
  [Fintype Ai][Fintype Hh][Fintype De][Fintype Tag][Fintype Pr][DecidableEq Co][DecidableEq Fr]
  [Fintype γ][Fintype κ][Fintype χ]
local instance (sites:Seed→Finset X)(r:ℝ):
  DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable (OG:ActualOwnerGeometry (Y:=X)(Seed:=Seed)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke)
  (A:=Ai)(H:=Hh)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (OV:ActualOwnerValues (Z:=Used→ℝ)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke)
  (A:=Ai)(H:=Hh)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (ratio:γ→(Used→ℝ)→ℂ)(base score:(Used→ℝ)→ℂ)
local notation "Weight" => actualOldReverseGeneratedGroupScalarWeight432 OG OV β ratio base score
local notation "Raw" =>
  actualOldLaterSelectedGroupRaw432 D SLog mult roles T W0 W agree ho hc Lw allowed
    w A Sraw Zreads I0 cs0 odd y β divisor Vg chart Weight
local notation "ScalarDensity" =>
  (fun z:Used→ℝ=>‖Weight z‖*‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖)

theorem actualOldReverseGeneratedSelectedGroupIntegratedCost432
    (hr:0≤OG.r)(hdiam:∀ l x,x∈OG.anchors l→∀ y,y∈OG.anchors l→dist x y≤8*OG.r)
    (hfrozen:∀l∈OG.frozen,∃s,OG.fsite l∈originalFullSeedHalo851 OG.sites OG.r s)
    (ec t:ℝ)(hw:∀h,0≤OG.w h)(hsum:∑h,OG.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask OG.sites OG.r owner (OG.affine h p)=true→OG.selected h p=false)
    (hNum:∀owner:originalFullSeedComponent851 OG.sites OG.r,∀z,
      GeneratedOwnerNumerics OG.sites OG.r owner OG.fine OG.noise OG.coarse OG.compl OG.affine
        (OV.rows z) OG.w OG.selected (OV.cur z) (OV.mean z) β OG.frozen OG.fsite (OV.sg z)
        OG.anchorsDe OG.anchorsTag OG.anchorsPr OG.kindPr (OV.detLog z) (OV.likelihood z) (OV.profile z) ec t)
    (F:γ→(Used→ℝ)→ℝ)(Pscore:(Used→ℝ)→ℝ)(B₀:ℝ)
    (hF0:∀g z,0≤F g z)(hB₀:0≤B₀)
    (hratio:∀g z,‖ratio g z‖≤F g z)(hbase:∀z,‖base z‖≤B₀)
    (hscore:∀z,‖score z‖≤Pscore z)
    (rare:κ×χ↪Used)(Rrare:ℝ)
    (hrare:∀z,¬(∀j:κ,Rrare^2≤∑ c:χ,(z (rare (j,c)))^2)→base z=0)
    (C:Matrix Used Used ℝ)
    (hQ:(actualHeldLocalPrecision w A Used y).PosDef)(hβ:0<β.re)
    {Kcap Dcap ar Sscore:ℝ}(hK:0<Kcap)
    (hC:(β.re • actualHeldLocalPrecision w A Used y)*C=1)
    (hcap:(Kcap • (1:Matrix Used Used ℝ)-C).PosSemidef)
    (ha:0≤ar)(has:2*ar≤1/(2*Kcap))
    (d:γ→Used→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dcap)
    (hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kcap))
    (hmF:∀g,Measurable (F g))
    (hFbound:∀g z,F g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤Sscore)(hmP:Measurable Pscore)
    (hP:∀z,0≤Pscore z∧Pscore z≤Sscore*(1+∑i,(z i)^2)^k)
    (hf:Measurable Weight)
    (s b ρ ρnext:ℝ)(hb:0<b)(hs:0≤s)(hρ:0<ρ)(hAbs:h*s+2*Real.sqrt b≤ρ)
    (hρnext:0≤ρnext)(hCarry:ρnext≤h)
    (hPos:∀F∈p,∀J A,0≤F J A)(hDiv:0≤divPrice)(hG:∀B,0≤gPrice B)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (z0:Chart)
    (hPoint:∀out (z:Used→ℝ),
      ‖actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)‖≤GroupPrice out)
    (hMeas:∀out,AEStronglyMeasurable (fun z:Used→ℝ=>
      actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)*Weight z*actualComplexDensity (actualHeldLocalPrecision w A Used y) β z)):
    let ownerPrice:=fun owner:originalFullSeedComponent851 OG.sites OG.r=>
      Real.exp (-β.re*ec*t^2*(nativeOwnerCount OG.sites OG.r owner:ℝ)/2)
    let B:=(∏owner∈Finset.univ.image (originalFullSeedOwner851 OG.sites OG.r),ownerPrice owner)*B₀
    let price:=ENNReal.ofReal B*
      (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kcap*Dcap)*(∑g,x g))))^(1/4:ℝ)*
      (ENNReal.ofReal (Real.exp ((2*ar*Kcap*(Fintype.card χ:ℝ)-ar*Rrare^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
      (ENNReal.ofReal (Sscore^2*((2*k).factorial:ℝ)*
        (4*(1+Kcap)*((Fintype.card Used:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    let R0:ℝ:=(ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card Used:ℝ)/2))*price).toReal
    (∀out:Finset Out,‖Raw out‖≤GroupPrice out*R0/h^out.card) ∧
    (∑out:Finset Out,ρnext^out.card*‖Raw out‖)≤
      (divPrice*(∑B:Finset Out,gPrice B)*
        actualOldPositivePartitionChoice432 (p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)) I0 cs0*
        (∑j:Fin Lw.count,Lw.price j*(ρ+1/(2*ρ))^(Lw.raw j).length))*R0:=by
  intro ownerPrice B price R0
  have hScalar:=actualOldReverseGeneratedGroupScalarPrice432 OG OV hr hdiam hfrozen β hβ ec t
    hw hsum hNoInner hNum ratio base score F Pscore B₀ hF0 hB₀ hratio hbase hscore rare Rrare hrare
    (actualHeldLocalPrecision w A Used y) C hQ hK hC hcap ha has
    d x hd hx hD hsmall hmF hFbound k hS hmP hP hf
  change Integrable ScalarDensity∧(∫z:Used→ℝ,ScalarDensity z)≤R0 at hScalar
  have hInt:∀out,Integrable (fun z:Used→ℝ=>
      actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)*Weight z*actualComplexDensity (actualHeldLocalPrecision w A Used y) β z):=by
    intro out
    have hd:Integrable (fun z=>GroupPrice out*ScalarDensity z):=
      hScalar.1.const_mul _
    apply hd.mono' (hMeas out)
    filter_upwards with z
    rw [norm_mul,norm_mul]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hPoint out z)
      (mul_nonneg (norm_nonneg (Weight z))
        (norm_nonneg (actualComplexDensity (actualHeldLocalPrecision w A Used y) β z)))
  constructor
  · intro out
    exact actualOldLaterSelectedGroupRaw_price432 D SLog mult roles T W0 W agree ho hc Lw allowed
      w A Sraw Zreads I0 cs0 odd h y hh β divisor Vg chart Weight p divPrice gPrice wo wp
      R0 out (hPoint out) (hInt out) hScalar.1 hScalar.2
  · exact actualOldSelectedGroupIntegratedFullCost432 D SLog mult roles T W0 W agree ho hc Lw
      allowed w A Sraw Zreads I0 cs0 odd h y hh β divisor Vg chart Weight p divPrice gPrice wo wp
      R0 s b ρ ρnext hb hs hρ hAbs hρnext hCarry hPos hDiv hG hwo hwp hopen hpair
      z0 hPoint hInt hScalar.1 hScalar.2

end Incident
end
end Step17Source.Occupied.Marked
