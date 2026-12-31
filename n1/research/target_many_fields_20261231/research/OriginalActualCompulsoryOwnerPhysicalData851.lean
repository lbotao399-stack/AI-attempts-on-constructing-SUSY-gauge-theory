import OriginalActualCompulsoryOwnerReindex851

/-! The actual per-owner physical factor/row data carried to original
(12.9). There is no field asserting a norm of the complete owner or
the final integral; every field is a true physical roster, native
energy/affine/scalar input or explicit factor incidence map. -/
namespace XuGap.ActualCompulsoryOwnerPhysicalData851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyExponential851
 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851 ActualCompulsoryScalarProduct851
 ActualCompulsoryOwnerReindex851
open scoped BigOperators
noncomputable section
variable {Y F B C K A H Fr De Li M U:Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H][DecidableEq C]

structure NativeOwnerData (mandatory:Finset M)(frozenLabels:Finset U)
    (mf:M→ℂ)(ff:U→ℂ)(β:ℂ)(c t:ℝ)(N:ℕ) where
  inner : Y→Bool
  full : Y→Bool
  fine : H→F→Y
  noise : H→B→Y
  coarse : H→C→Y
  compl : H→K→Y
  affine : H→A→Y
  D : H→Rows F B C K
  w : H→ℝ
  selected : H→A→Bool
  cur : H→A→ℝ
  mean : H→A→ℝ
  frozen : Finset Fr
  detRows : Finset De
  physical : Finset Li
  sg : ℂ
  detLog : De→ℂ
  factor : Li→ℂ
  E : ℝ
  L : ℝ
  G : ℝ
  P : ℝ
  Bf : ℝ
  Bd : ℝ
  toPhysical : M⊕U → (EnergyRow H F B C K A) ⊕ (Fr ⊕ (De ⊕ Li))
  fromPhysical : ((EnergyRow H F B C K A) ⊕ (Fr ⊕ (De ⊕ Li))) → M⊕U
  hTo : ∀ l∈mandatory.disjSum frozenLabels,toPhysical l∈
      (ownerRows full (energyAnchor fine noise coarse compl affine)).disjSum
        (frozen.disjSum (detRows.disjSum physical))
  hFrom : ∀ l∈(ownerRows full (energyAnchor fine noise coarse compl affine)).disjSum
        (frozen.disjSum (detRows.disjSum physical)),fromPhysical l∈mandatory.disjSum frozenLabels
  hLeft : ∀ l∈mandatory.disjSum frozenLabels,fromPhysical (toPhysical l)=l
  hRight : ∀ l∈(ownerRows full (energyAnchor fine noise coarse compl affine)).disjSum
        (frozen.disjSum (detRows.disjSum physical)),toPhysical (fromPhysical l)=l
  hValue : ∀ l∈mandatory.disjSum frozenLabels,Sum.elim mf ff l =
      Sum.elim (fun e=>Complex.exp (-β*(energyValue D w selected cur mean e:ℂ)))
        (Sum.elim (fun _=>sg⁻¹) (Sum.elim (fun d=>Complex.exp (detLog d)) factor)) (toPhysical l)
  hSub : ∀ x:Y,inner x=true → full x=true
  hw : ∀ h:H,0≤w h
  hsum : ∑ h:H,w h=1
  hNoInner : ∀ h:H,∀ p:A,inner (affine h p)=true → selected h p=false
  hInner : ∀ h:H,E≤rawOwnedEnergy inner (fine h) (noise h) (coarse h) (compl h) (D h)
  hAnn : (-L)≤∑ h:H,(w h*rawOwnedEnergy (outerOwner inner full) (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner inner full) (affine h) (selected h) (cur h))
  hReserve : c*t^2*(N:ℝ)≤E-L
  hG : 0≤G
  hP : 0≤P
  hsg : ‖sg⁻¹‖≤Real.exp G
  hdet : ∀ d∈detRows,(detLog d).re≤P
  hfactor : ∀ l∈physical,‖factor l‖≤1
  hF : (frozen.card:ℝ)≤Bf*(N:ℝ)
  hD : (detRows.card:ℝ)≤Bd*(N:ℝ)
  hAbsorb : G*Bf+P*Bd≤β.re*c*t^2/2

theorem NativeOwnerData.bound {mandatory:Finset M}{frozenLabels:Finset U}
    {mf:M→ℂ}{ff:U→ℂ}{β:ℂ}{c t:ℝ}{N:ℕ}
    (h:NativeOwnerData (Y:=Y) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H)
      (Fr:=Fr) (De:=De) (Li:=Li) mandatory frozenLabels mf ff β c t N)
    (hβ:0≤β.re):
    ‖(∏ l∈mandatory,mf l)*(∏ l∈frozenLabels,ff l)‖≤Real.exp (-β.re*c*t^2*(N:ℝ)/2):=
  actualCompulsoryReindexedOwner h.inner h.full h.fine h.noise h.coarse h.compl h.affine
    h.D h.w h.selected h.cur h.mean h.frozen h.detRows h.physical h.sg h.detLog h.factor
    β c t h.E h.L h.G h.P h.Bf h.Bd N mandatory frozenLabels mf ff
    h.toPhysical h.fromPhysical h.hTo h.hFrom h.hLeft h.hRight h.hValue
    h.hSub h.hw h.hsum h.hNoInner h.hInner h.hAnn h.hReserve hβ h.hG h.hP h.hsg h.hdet h.hfactor h.hF h.hD h.hAbsorb
end
end XuGap.ActualCompulsoryOwnerPhysicalData851
#print axioms XuGap.ActualCompulsoryOwnerPhysicalData851.NativeOwnerData.bound
