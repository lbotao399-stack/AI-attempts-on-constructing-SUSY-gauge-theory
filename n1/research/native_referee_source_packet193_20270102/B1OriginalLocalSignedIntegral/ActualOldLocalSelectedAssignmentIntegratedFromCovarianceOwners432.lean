import ActualOldLocalAssignmentOwnerMagnitudeTilt432
import ActualOldLocalSelectedAssignmentPreSumIntegrated432
import ActualOldNativeLocalPresumPrincipalCovariance432
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualWickPhysicalKey851 ActualWickGeneratedBase851 ActualRecordPathAssignments851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
 ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open Step17Source.Occupied.Marked MeasureTheory Matrix
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr Out SK I:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [LinearOrder Out][Fintype Out][Fintype SK][Fintype I][DecidableEq I]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable {γ κ χ:Type}[Fintype γ][Fintype κ][Fintype χ]
variable (Used:Finset I)
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Used→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=Used→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b1LocalCovOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(Used→ℝ)→ℂ)(score:(Used→ℝ)→ℂ)(e:κ×χ↪Used)(R:ℝ)
local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
local notation "Live"=>actualLocalSelectedAssignmentLive432 G V W Owners β ratio score e R
local notation "Payload"=>actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R
def actualLocalSelectedAssignmentIntegratedFromCovarianceOwners432
    (hβ:0<β.re)(Cfull:Matrix I I ℝ)(hCov:Cfull.PosDef)(Kfull:ℝ)(hK:0<Kfull)
    (hUpper:(Kfull•(1:Matrix I I ℝ)-Cfull).PosSemidef)(y:ℝ)(hy:0<y)
    (hr:0≤G.r)(c t μ lam:ℝ)(ht:0<t)(hμ:0≤μ)(hlam:0≤lam)(hLamBound:lam≤β.re*μ*t/2)
    (packet:(Used→ℝ)→ℝ)(hmPacket:Measurable packet)
    (M:(Used→ℝ)→ originalFullSeedComponent851 G.sites G.r → ℝ)(hM:∀z owner,0≤M z owner)
    (hPacket:∀z,Live z→packet z≤∑owner∈Owners,M z owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀z,Live z→∀owner∈Owners,∀h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (hNum:∀z,Live z→∀owner∈Owners,{N:GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t //
       c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M z owner≤N.E-N.L})
    (F0:γ→(Used→ℝ)→ℝ)(P0:(Used→ℝ)→ℝ)(hF0:∀g z,0≤F0 g z)
    (hratio:∀z,Live z→∀g,‖ratio g z‖≤F0 g z)(hscore:∀z,Live z→‖score z‖≤P0 z)
    (wo:(Used→ℝ)→∀i,O i→ℝ)(wp:(Used→ℝ)→∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:∀z,Live z→∀i p,‖W.openCoeff z i p‖≤wo z i p)
    (hp:∀z,Live z→∀i j p,‖W.pairCoeff z i j p‖≤wp z i j p)
    (hopen:∀z,Live z→∀i,∑p,wo z i p≤s)(hpair:∀z,Live z→∀i,∑j,∑p,wp z i j p≤b)
    (hscalar:∀z,Live z→‖W.scalar z‖≤scalarCap)
    {Dc ac S:ℝ}(ha:0≤ac)(has:2*ac≤1/(2*((y/β.re)*Kfull)))
    (d:γ→Used→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*((y/β.re)*Kfull)))
    (hmF:∀g,Measurable (F0 g))(hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤S)(hmP:Measurable P0)(hP:∀z,0≤P0 z ∧ P0 z≤S*(1+∑i,(z i)^2)^k)
    (hf:∀(a:ActualSelectedSlotAssignment432 W)(out:Finset Out),Measurable (Payload out a)):=
  let D:=Cfull.submatrix (fun i:Used=>i.val) (fun i:Used=>i.val)
  let Q:=y⁻¹•D⁻¹
  let C0:=(y/β.re)•D
  let h:=actualOldNativeLocalPresumPrincipalCovariance432 Cfull hCov Kfull hK hUpper Used y hy β hβ
  let hTilt:∀z,Live z→Real.exp (lam*packet z)*‖actualLocalAssignmentOwnerProduct432 G V Owners β z‖≤
      Real.exp (-(β.re*c*t^2/2)*cnt):=fun z live=>
    actualLocalAssignmentOwnerMagnitudeTilt432 G V Owners hr β hβ.le c t μ lam (packet z) ht hμ hlam hLamBound
      (M z) (fun owner _=>hM z owner) (hPacket z live) hw hsum (hNoInner z live) z (hNum z live)
  actualLocalSelectedAssignmentGuardedMagnitudeIntegrated432 G V W Owners β ratio score e R
    hβ Q C0 h.2.1 c t lam packet hmPacket hTilt F0 P0 hF0 hratio hscore
    wo wp s b scalarCap hh hb hs hs0 ho hp hopen hpair hscalar
    h.2.2.1 h.2.2.2.1 h.2.2.2.2 ha has d x hd hx hD hsmall hmF hFbound k hS hmP hP hf
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentIntegratedFromCovarianceOwners432
