import OriginalActualCompulsoryOwnerFinal851
import OriginalActualCompulsoryScalarProduct851

/-! Original (11.5) same owner as the native (10.11) and Corollary10.4.
The actual raw/selected/mean owner energy and frozen/link-determinant
scalar factors are assembled directly. No independent hEnergy or hSc
input remains in this receiver. The actual inner native numeric row
lower and actual annulus Taylor lower are its genuine suppliers. -/
namespace XuGap.ActualCompulsoryOwnerSource851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyExponential851
 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851 ActualCompulsoryScalarProduct851
open scoped BigOperators
noncomputable section
variable {Y F B C K A H Fr De Li:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H][DecidableEq C]

theorem actualCompulsoryOwnerSource (inner full:Y→Bool)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)
    (frozen:Finset Fr)(detRows:Finset De)(physical:Finset Li)(sg:ℂ)(detLog:De→ℂ)(factor:Li→ℂ)
    (β:ℂ)(c t E L G P Bf Bd:ℝ)(N:ℕ)
    (hSub:∀ x:Y,inner x=true → full x=true)(hw:∀ h:H,0≤w h)(hsum:∑ h:H,w h=1)
    (hNoInner:∀ h:H,∀ p:A,inner (affine h p)=true → selected h p=false)
    (hInner:∀ h:H,E≤rawOwnedEnergy inner (fine h) (noise h) (coarse h) (compl h) (D h))
    (hAnn:(-L)≤∑ h:H,(w h*rawOwnedEnergy (outerOwner inner full) (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner inner full) (affine h) (selected h) (cur h)))
    (hReserve:c*t^2*(N:ℝ)≤E-L)(hβ:0≤β.re)
    (hG:0≤G)(hP:0≤P)(hsg:‖sg⁻¹‖≤Real.exp G)(hdet:∀ d∈detRows,(detLog d).re≤P)
    (hfactor:∀ l∈physical,‖factor l‖≤1)(hF:(frozen.card:ℝ)≤Bf*(N:ℝ))(hD:(detRows.card:ℝ)≤Bd*(N:ℝ))
    (hAbsorb:G*Bf+P*Bd≤β.re*c*t^2/2):
    ‖compulsorySc frozen detRows physical sg detLog factor*
      (∏ l∈ownerRows full (energyAnchor fine noise coarse compl affine),
        Complex.exp (-β*(energyValue D w selected cur mean l:ℂ)))‖≤Real.exp (-β.re*c*t^2*(N:ℝ)/2):=by
  have hEnergy:=hReserve.trans (compulsoryEnergyFromPhysical inner full fine noise coarse compl affine
    D w selected cur mean hSub hw hsum hNoInner E L hInner hAnn)
  have hSc:=actualCompulsoryScBound frozen detRows physical sg detLog factor G P Bf Bd N hG hP hsg hdet hfactor hF hD
  exact actualCompulsoryOwnerModulus full (energyAnchor fine noise coarse compl affine)
    D w selected cur mean β (compulsorySc frozen detRows physical sg detLog factor) c t (G*Bf+P*Bd) N
    hβ hSc hEnergy hAbsorb

end
end XuGap.ActualCompulsoryOwnerSource851
#print axioms XuGap.ActualCompulsoryOwnerSource851.actualCompulsoryOwnerSource
