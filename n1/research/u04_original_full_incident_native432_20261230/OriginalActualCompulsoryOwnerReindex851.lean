import OriginalActualCompulsoryOwnerSource851

/-! Original (11.5) same owner as the native (10.11) and Corollary10.4.
The actual raw/selected/mean owner energy and frozen/link-determinant
scalar factors are assembled directly. No independent hEnergy or hSc
input remains in this receiver. The actual inner native numeric row
lower and actual annulus Taylor lower are its genuine suppliers. -/
namespace XuGap.ActualCompulsoryOwnerReindex851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyExponential851
 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851 ActualCompulsoryScalarProduct851
open scoped BigOperators
noncomputable section
variable {Y F B C K A H Fr De Li:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H][DecidableEq C]

theorem actualCompulsoryReindexedOwner (inner full:Y→Bool)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)
    (frozen:Finset Fr)(detRows:Finset De)(physical:Finset Li)(sg:ℂ)(detLog:De→ℂ)(factor:Li→ℂ)
    (β:ℂ)(c t E L G P Bf Bd:ℝ)(N:ℕ)
    {M U:Type}(mandatory:Finset M)(frozenLabels:Finset U)(mf:M→ℂ)(ff:U→ℂ)
    (toPhysical:M⊕U → (EnergyRow H F B C K A) ⊕ (Fr ⊕ (De ⊕ Li)))
    (fromPhysical:((EnergyRow H F B C K A) ⊕ (Fr ⊕ (De ⊕ Li))) → M⊕U)
    (hTo:∀ l∈mandatory.disjSum frozenLabels,toPhysical l∈
      (ownerRows full (energyAnchor fine noise coarse compl affine)).disjSum
        (frozen.disjSum (detRows.disjSum physical)))
    (hFrom:∀ l∈(ownerRows full (energyAnchor fine noise coarse compl affine)).disjSum
        (frozen.disjSum (detRows.disjSum physical)),fromPhysical l∈mandatory.disjSum frozenLabels)
    (hLeft:∀ l∈mandatory.disjSum frozenLabels,fromPhysical (toPhysical l)=l)
    (hRight:∀ l∈(ownerRows full (energyAnchor fine noise coarse compl affine)).disjSum
        (frozen.disjSum (detRows.disjSum physical)),toPhysical (fromPhysical l)=l)
    (hValue:∀ l∈mandatory.disjSum frozenLabels,Sum.elim mf ff l =
      Sum.elim (fun e=>Complex.exp (-β*(energyValue D w selected cur mean e:ℂ)))
        (Sum.elim (fun _=>sg⁻¹) (Sum.elim (fun d=>Complex.exp (detLog d)) factor)) (toPhysical l))
    (hSub:∀ x:Y,inner x=true → full x=true)(hw:∀ h:H,0≤w h)(hsum:∑ h:H,w h=1)
    (hNoInner:∀ h:H,∀ p:A,inner (affine h p)=true → selected h p=false)
    (hInner:∀ h:H,E≤rawOwnedEnergy inner (fine h) (noise h) (coarse h) (compl h) (D h))
    (hAnn:(-L)≤∑ h:H,(w h*rawOwnedEnergy (outerOwner inner full) (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner inner full) (affine h) (selected h) (cur h)))
    (hReserve:c*t^2*(N:ℝ)≤E-L)(hβ:0≤β.re)
    (hG:0≤G)(hP:0≤P)(hsg:‖sg⁻¹‖≤Real.exp G)(hdet:∀ d∈detRows,(detLog d).re≤P)
    (hfactor:∀ l∈physical,‖factor l‖≤1)(hF:(frozen.card:ℝ)≤Bf*(N:ℝ))(hD:(detRows.card:ℝ)≤Bd*(N:ℝ))
    (hAbsorb:G*Bf+P*Bd≤β.re*c*t^2/2):
    ‖(∏ l∈mandatory,mf l)*(∏ l∈frozenLabels,ff l)‖≤Real.exp (-β.re*c*t^2*(N:ℝ)/2):=by
  have hexact : (∏ l∈mandatory.disjSum frozenLabels,Sum.elim mf ff l) =
      ∏ e∈(ownerRows full (energyAnchor fine noise coarse compl affine)).disjSum
        (frozen.disjSum (detRows.disjSum physical)),
        Sum.elim (fun e=>Complex.exp (-β*(energyValue D w selected cur mean e:ℂ)))
          (Sum.elim (fun _=>sg⁻¹) (Sum.elim (fun d=>Complex.exp (detLog d)) factor)) e :=
    Finset.prod_nbij' toPhysical fromPhysical hTo hFrom hLeft hRight hValue
  simp only [Finset.prod_disjSum,Sum.elim_inl,Sum.elim_inr] at hexact
  rw [hexact]
  have hn:=ActualCompulsoryOwnerSource851.actualCompulsoryOwnerSource inner full fine noise coarse compl affine
    D w selected cur mean frozen detRows physical sg detLog factor β c t E L G P Bf Bd N
    hSub hw hsum hNoInner hInner hAnn hReserve hβ hG hP hsg hdet hfactor hF hD hAbsorb
  simpa only [compulsorySc,mul_assoc,mul_left_comm,mul_comm] using hn

end
end XuGap.ActualCompulsoryOwnerReindex851
#print axioms XuGap.ActualCompulsoryOwnerReindex851.actualCompulsoryReindexedOwner
