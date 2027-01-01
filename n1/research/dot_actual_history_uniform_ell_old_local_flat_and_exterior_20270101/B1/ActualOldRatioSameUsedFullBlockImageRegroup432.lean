import ActualOldRatioAllSelectedPhysicalBlockMayer432
import ActualOldRatioSameUsedSubsetIntegratedRegroup432

/-! Simultaneous finite selected physical block regroup on the
same actual saturated Used Gaussian. The entire pulled observer
is common BEFORE integration; equality of its numerical average
alone is not enough. Original raw terms have possibly smaller
Used domains and must have the literal same integral after
restriction from this actual principal marginal. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 Step17Source.Occupied.HardTwo MeasureTheory
open XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
noncomputable section
variable {I G RR Label Block:Type}[Fintype I][DecidableEq I][DecidableEq G]
  [Fintype RR][Fintype Label][DecidableEq Label][DecidableEq Block]
variable (w:Windows I G)(rows:Rows G RR)(Used:Finset I)(y:ℝ)(β:ℂ)
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)
local notation "U"=>↥Used
local notation "Sel"=>ActualOldRatioSelectedImage432 S q H
local instance:Fintype Sel:=Fintype.ofFinite _
local notation "ρ" z=>actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z
variable (F Weight:(U→ℝ)→ℂ)(a:Label→(U→ℝ)→ℂ)
local notation "m" l z=>Complex.exp(a l z)-1
local notation "group" z=>∏b:H,(Complex.exp (∑l∈actualOldRatioFiniteBlockFiber432 S q b.val,a l z)-1)
variable (hInt:∀T:Sel,Integrable
  (fun z:U→ℝ=>F z*actualOldRatioSubsetWeight432 Weight a T.val z*ρ z))

theorem actualOldRatioSameUsedFullBlockImageRegroup432:
    (∑T:Sel,actualOldNextUsedBasisIntegral432 w rows Used y β
      (actualOldRatioSubsetWeight432 Weight a T.val) F)=
      actualOldNextUsedBasisIntegral432 w rows Used y β (fun z=>Weight z*group z) F:=by
  classical
  unfold actualOldNextUsedBasisIntegral432
  rw [←integral_finset_sum _ (fun T _=>hInt T)]
  apply integral_congr_ae
  filter_upwards [] with z
  have he:∀T:Sel,F z*actualOldRatioSubsetWeight432 Weight a T.val z*ρ z=
      (F z*Weight z*ρ z)*(∏l∈T.val,m l z):=by
    intro T;unfold actualOldRatioSubsetWeight432;ring
  simp_rw [he]
  rw [←Finset.mul_sum,actualOldRatioAllSelectedBlockMayer432 S q H (fun l=>a l z)]
  ring

/-- Same original actual Γ/cs integrals, all physical block fibers
chosen nonempty. hRaw requires the genuine pointwise observer
pullback and full original ratio product, with same actual
normalization and no lost guards, before this algebra is used. -/
variable (Raw:Sel→ℂ)
variable (hRaw:∀T:Sel,Raw T=
    actualOldNextUsedBasisIntegral432 w rows Used y β
      (actualOldRatioSubsetWeight432 Weight a T.val) F)

theorem actualOldRatioOriginalFullBlockImageRegroup432:
    (∑T:Sel,Raw T)=
      actualOldNextUsedBasisIntegral432 w rows Used y β (fun z=>Weight z*group z) F:=by
  simp_rw [hRaw]
  exact actualOldRatioSameUsedFullBlockImageRegroup432 w rows Used y β S q H F Weight a hInt

end
end Step17Source.Occupied.Marked
