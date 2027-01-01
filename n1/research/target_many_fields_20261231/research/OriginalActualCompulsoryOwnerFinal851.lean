import OriginalActualOwnerEnergyBinding851
import OriginalActualOwnerEnergyExponential851

/-! Original §11.1 (11.5) compulsory owner: raw H2 and H200 annulus
are one exact physical anchor partition. Every channel is weighted
once, and the true selected affine subtraction stays in the annulus;
positive mean rows are retained. Same scalar extraction and β modulus. -/
namespace XuGap.ActualCompulsoryOwnerFinal851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyExponential851 ActualOwnerEnergyBinding851
open scoped BigOperators
noncomputable section
variable {Y F B C K A H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H][DecidableEq C]

def outerOwner (inner full:Y→Bool)(x:Y):Bool:=full x && !(inner x)

theorem ownerMaskSplit {I:Type}[Fintype I](inner full:Y→Bool)(anchor:I→Y)(e:I→ℝ)
    (h:∀ x:Y,inner x=true → full x=true):
    (∑ i:I,if full (anchor i) then e i else 0)=
      (∑ i:I,if inner (anchor i) then e i else 0)+(∑ i:I,if outerOwner inner full (anchor i) then e i else 0):=by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi:inner (anchor i)
  · cases hf:full (anchor i) <;> simp [outerOwner,hi,hf]
  · have hf:=h (anchor i) hi
    simp [outerOwner,hi,hf]

theorem rawOwnerMaskSplit (inner full:Y→Bool)(fine:F→Y)(noise:B→Y)(coarse:C→Y)(compl:K→Y)
    (D:Rows F B C K)(h:∀ x:Y,inner x=true → full x=true):
    rawOwnedEnergy full fine noise coarse compl D=
      rawOwnedEnergy inner fine noise coarse compl D+rawOwnedEnergy (outerOwner inner full) fine noise coarse compl D:=by
  rw [←rawAnchorExact,←rawAnchorExact,←rawAnchorExact]
  exact ownerMaskSplit inner full (rawAnchor fine noise coarse compl) (rawValue D) h

def negativeAffine (own:Y→Bool)(affine:A→Y)(selected:A→Bool)(cur:A→ℝ):ℝ:=
  ∑ p:A,if own (affine p) ∧ selected p then -(cur p)^2/2 else 0

theorem affineAnnulusLower (inner full:Y→Bool)(affine:A→Y)(selected:A→Bool)(cur mean:A→ℝ)
    (hNoInner:∀ p:A,inner (affine p)=true → selected p=false):
    negativeAffine (outerOwner inner full) affine selected cur≤affineOwnedEnergy full affine selected cur mean:=by
  unfold negativeAffine affineOwnedEnergy
  apply Finset.sum_le_sum
  intro p _
  cases hi:inner (affine p)
  · cases hf:full (affine p)
    · simp [outerOwner,hi,hf]
    · cases hs:selected p <;> simp [outerOwner,hi,hf]
      nlinarith only [sq_nonneg (mean p)]
  · have hs:=hNoInner p hi
    simp [hs,outerOwner,hi]

/-- The genuine sector (11.2) mean term cannot be used to cancel the
H2 reserve: no selected affine row is anchored there. The true annular
raw loss contains the same selected affine subtraction and raw weight. -/
theorem compulsoryEnergyFromPhysical (inner full:Y→Bool)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)
    (hSub:∀ x:Y,inner x=true → full x=true)(hw:∀ h:H,0≤w h)(hsum:∑ h:H,w h=1)
    (hNoInner:∀ h:H,∀ p:A,inner (affine h p)=true → selected h p=false)
    (E L:ℝ)(hInner:∀ h:H,E≤rawOwnedEnergy inner (fine h) (noise h) (coarse h) (compl h) (D h))
    (hAnn:(-L)≤∑ h:H,(w h*rawOwnedEnergy (outerOwner inner full) (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner inner full) (affine h) (selected h) (cur h))):
    E-L≤ownerEnergy full (energyAnchor fine noise coarse compl affine) D w selected cur mean:=by
  rw [actualOwnerEnergyExact]
  have hLower:(∑ h:H,(w h*E+(w h*rawOwnedEnergy (outerOwner inner full) (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner inner full) (affine h) (selected h) (cur h))))≤
      ∑ h:H,(w h*rawOwnedEnergy full (fine h) (noise h) (coarse h) (compl h) (D h)+
        affineOwnedEnergy full (affine h) (selected h) (cur h) (mean h)):=by
    apply Finset.sum_le_sum
    intro h _
    rw [rawOwnerMaskSplit inner full _ _ _ _ _ hSub,mul_add]
    have hh:=mul_le_mul_of_nonneg_left (hInner h) (hw h)
    have ha:=affineAnnulusLower inner full (affine h) (selected h) (cur h) (mean h) (hNoInner h)
    linarith only [hh,ha]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,hsum,one_mul] at hLower
  linarith only [hLower,hAnn]

/-- Original same owner scalar factor Sc and real energy reserve.
Fixed-L log/Haar/window normalization cost is paid by a strict
remaining β t² owner margin, not by an independent normalizer. -/
theorem actualCompulsoryOwnerModulus (full:Y→Bool)(anchor:EnergyRow H F B C K A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)
    (β Sc:ℂ)(c t Λ:ℝ)(N:ℕ)(hβ:0≤β.re)(hSc:‖Sc‖≤Real.exp (Λ*(N:ℝ)))
    (hEnergy:c*t^2*(N:ℝ)≤ownerEnergy full anchor D w selected cur mean)
    (hAbsorb:Λ≤β.re*c*t^2/2):
    ‖Sc*(∏ l∈ownerRows full anchor,Complex.exp (-β*(energyValue D w selected cur mean l:ℂ)))‖≤
      Real.exp (-β.re*c*t^2*(N:ℝ)/2):=by
  refine (ownerProductSc full anchor D w selected cur mean β Sc (Λ*(N:ℝ)) (c*t^2*(N:ℝ)) hβ hSc hEnergy).trans ?_
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_right hAbsorb (Nat.cast_nonneg N)
  nlinarith only [hh]

end
end XuGap.ActualCompulsoryOwnerFinal851
#print axioms XuGap.ActualCompulsoryOwnerFinal851.rawOwnerMaskSplit
#print axioms XuGap.ActualCompulsoryOwnerFinal851.affineAnnulusLower
#print axioms XuGap.ActualCompulsoryOwnerFinal851.compulsoryEnergyFromPhysical
#print axioms XuGap.ActualCompulsoryOwnerFinal851.actualCompulsoryOwnerModulus
