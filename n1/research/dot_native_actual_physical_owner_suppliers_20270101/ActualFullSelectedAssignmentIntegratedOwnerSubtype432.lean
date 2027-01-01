import ActualFullSelectedAssignmentPreSumIntegrated432

/-! Exact same original structural live termwise absolute integral,
now receives one actual physical strengthened owner numerical subtype
per owner and projects both number data and magnitude reserve. No
independent hMag selected separately; native owner count positivity
follows from the literal connected-component construction. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualWickPhysicalKey851 ActualWickGeneratedBase851 ActualRecordPathAssignments851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
 ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators ENNReal
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
local instance (sites:Seed→Finset Y)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable {γ ι κ χ:Type}[Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
variable (G1:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V1:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W1:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))

/-- Literal same physical Gaussian pre-sum and magnitude tilt, one
nonnegative finite all-assignment root. -/
theorem actualFullSelectedAssignmentIntegratedOwnerSubtype432
    (hr:0≤G1.r)(hdiam:∀l x,x∈G1.anchors l→∀y,y∈G1.anchors l→dist x y≤8*G1.r)
    (hfrozen:∀l∈G1.frozen,∃s,G1.fsite l∈originalFullSeedHalo851 G1.sites G1.r s)
    (ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (F0:γ→(ι→ℝ)→ℝ)(P0:(ι→ℝ)→ℝ)(hF0:∀g z,0≤F0 g z)
    (e:κ×χ↪ι)(R:ℝ)(Q C0:Matrix ι ι ℝ)(hQ:Q.PosDef)(β:ℂ)(hβ:0<β.re)
    (hratio:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀g,‖ratio g z‖≤F0 g z)
    (hscore:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→‖score z‖≤P0 z)
    (c t μ lam:ℝ)(ht:0<t)(hμ:0≤μ)(hlam:0≤lam)(hLamBound:lam≤β.re*μ*t/2)
    (packet:(ι→ℝ)→ℝ)(hmPacket:Measurable packet)
    (M:(ι→ℝ)→ originalFullSeedComponent851 G1.sites G1.r→ℝ)(hM:∀z owner,0≤M z owner)
    (hPacket:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→
      packet z≤∑owner∈Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r),M z owner)
    (hw:∀h,0≤G1.w h)(hsum:∑h,G1.w h=1)
    (hNoInner:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→
      ∀owner h p,actualInnerUnionMask G1.sites G1.r owner (G1.affine h p)=true→G1.selected h p=false)
    (hOwner:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→
      ∀owner:originalFullSeedComponent851 G1.sites G1.r,
        {N:GeneratedOwnerNumerics G1.sites G1.r owner
          G1.fine G1.noise G1.coarse G1.compl G1.affine (V1.rows z) G1.w G1.selected
          (V1.cur z) (V1.mean z) β G1.frozen G1.fsite (V1.sg z) G1.anchorsDe G1.anchorsTag
          G1.anchorsPr G1.kindPr (V1.detLog z) (V1.likelihood z) (V1.profile z) c t //
          c*t^2*(nativeOwnerCount G1.sites G1.r owner:ℝ)+μ*t*M z owner≤N.E-N.L})
    (wo:(ι→ℝ)→∀i,O i→ℝ)(wp:(ι→ℝ)→∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W1.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i p,‖W1.openCoeff z i p‖≤wo z i p)
    (hp:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i j p,‖W1.pairCoeff z i j p‖≤wp z i j p)
    (hopen:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i,∑p,wo z i p≤s)
    (hpair:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i,∑j,∑p,wp z i j p≤b)
    (hscalar:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→‖W1.scalar z‖≤scalarCap)
    {Kc Dc ac S:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcap:(Kc • (1:Matrix ι ι ℝ)-C0).PosSemidef)(ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→ι→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))(hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤S)(hmP:Measurable P0)(hP:∀z,0≤P0 z ∧ P0 z≤S*(1+∑i,(z i)^2)^k)
    (hf:∀(a:ActualSelectedSlotAssignment432 W1)(out:Finset Out),
      Measurable (actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e R out a)):
    let f:=actualSelectedAssignmentTilt432 G1 V1 W1 β ratio score e R lam packet
    let B:=Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))*
      (scalarCap*(s+2*(Real.sqrt b/W1.h))^n)
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻z,∑a:ActualSelectedSlotAssignment432 W1,∑out:Finset Out,
      ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*
        ((Real.exp (lam*packet z):ℂ)*actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e R out a z)‖)≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
      Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*f z):=by
  classical
  have hN:∀owner:originalFullSeedComponent851 G1.sites G1.r,
      0<nativeOwnerCount G1.sites G1.r owner:=by
    intro owner
    apply nativeOwnerNonempty G1.sites G1.r owner
    exact owner.ind (fun s=>⟨s,rfl⟩)
  exact actualFullSelectedAssignmentGuardedMagnitudeIntegrated432 G1 V1 W1 hr hdiam hfrozen
    ratio score F0 P0 hF0 e R Q C0 hQ β hβ hratio hscore c t μ lam ht hμ hlam hLamBound
    packet hmPacket M hM hN hPacket hw hsum hNoInner
    (fun z hl owner=>(hOwner z hl owner).val) (fun z hl owner=>(hOwner z hl owner).property)
    wo wp s b scalarCap hh hb hs hs0 ho hp hopen hpair hscalar
    hK hC hcap ha has d x hd hx hD hsmall hmF hFbound k hS hmP hP hf

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullSelectedAssignmentIntegratedOwnerSubtype432
