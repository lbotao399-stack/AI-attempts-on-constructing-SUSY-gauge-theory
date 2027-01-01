import OriginalActualOwnerEnergyExponential851
import OriginalActualOwnerRawFromNative851

/-! Exact actual H200 anchor/physical energy occurrence binding.
The true raw channel weights are applied once. The selected affine
subtraction and positive mean rows use their same actual anchor and
mask, and are not part of a second normalized owner law. -/
namespace XuGap.ActualOwnerEnergyBinding851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyExponential851
 ActualPhysicalRowPriceBinding851 ActualNativeOwnerRawReserve851
open scoped BigOperators
noncomputable section
variable {Y F B C K A H:Type} [Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [DecidableEq C]

def rawOwned (own:Y→Bool)(anchor:I→Y)[Fintype I]:Finset I:=Finset.univ.filter (fun p=>own (anchor p)=true)

def rawOwnedEnergy (own:Y→Bool)(fine:F→Y)(noise:B→Y)(coarse:C→Y)(compl:K→Y)(D:Rows F B C K):ℝ:=
  (∑ p∈rawOwned own fine,fineEnergy D p)+(∑ b∈rawOwned own noise,noiseEnergy D b)+
  (∑ q∈rawOwned own coarse,coarseEnergy D q)+(∑ q∈rawOwned own coarse,mismatchEnergy D q)+
  (∑ k∈rawOwned own compl,complementEnergy D k)+(∑ q∈rawOwned own coarse,defectEnergy D q)

theorem rawAnchorExact (own:Y→Bool)(fine:F→Y)(noise:B→Y)(coarse:C→Y)(compl:K→Y)(D:Rows F B C K):
    (∑ l:RawRow F B C K,if own (rawAnchor fine noise coarse compl l) then rawValue D l else 0)=
      rawOwnedEnergy own fine noise coarse compl D:=by
  classical
  simp only [Fintype.sum_sum_type,rawValue,rawAnchor,rawOwnedEnergy,rawOwned,Finset.sum_filter]
  ring

def affineOwnedEnergy (own:Y→Bool)(affine:A→Y)(selected:A→Bool)(cur mean:A→ℝ):ℝ:=
  ∑ p:A,if own (affine p) ∧ selected p then ((mean p)^2-(cur p)^2)/2 else 0

theorem actualOwnerEnergyExact (own:Y→Bool)(fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)
    (affine:H→A→Y)(D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ):
    ownerEnergy own (energyAnchor fine noise coarse compl affine) D w selected cur mean=
      ∑ h:H,(w h*rawOwnedEnergy own (fine h) (noise h) (coarse h) (compl h) (D h)+
        affineOwnedEnergy own (affine h) (selected h) (cur h) (mean h)):=by
  classical
  unfold ownerEnergy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Fintype.sum_sum_type,energyValue,energyAnchor]
  rw [←rawAnchorExact own (fine h) (noise h) (coarse h) (compl h) (D h)]
  simp only [Finset.mul_sum]
  have hraw:(∑ l:RawRow F B C K,if own (rawAnchor (fine h) (noise h) (coarse h) (compl h) l) then w h*rawValue (D h) l else 0)=
      ∑ l:RawRow F B C K,w h*(if own (rawAnchor (fine h) (noise h) (coarse h) (compl h) l) then rawValue (D h) l else 0):=by
    apply Finset.sum_congr rfl
    intro l _
    cases own (rawAnchor (fine h) (noise h) (coarse h) (compl h) l) <;> simp
  simp only [Fintype.sum_sum_type] at hraw ⊢
  rw [hraw]
  unfold affineOwnedEnergy
  have hAff:(∑ p:A,if own (affine h p) then (if selected h p then -(cur h p)^2/2 else 0) else 0)+
      (∑ p:A,if own (affine h p) then (if selected h p then (mean h p)^2/2 else 0) else 0)=
      ∑ p:A,if own (affine h p) ∧ selected h p then ((mean h p)^2-(cur h p)^2)/2 else 0:=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    cases own (affine h p) <;> cases selected h p <;> simp
    ring
  linarith only [hAff]

end
end XuGap.ActualOwnerEnergyBinding851
#print axioms XuGap.ActualOwnerEnergyBinding851.rawAnchorExact
#print axioms XuGap.ActualOwnerEnergyBinding851.actualOwnerEnergyExact
