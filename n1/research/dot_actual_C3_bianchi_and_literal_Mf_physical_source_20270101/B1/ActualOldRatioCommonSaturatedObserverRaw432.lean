import ActualOldRatioFullAmbientObserverIntegral432
import ActualOldRatioSameUsedFullBlockImageRegroup432

/-! Supply hRaw on a single common physical saturated Used
chart by equating the entire pointwise pulled actual observers
in their same original ambient Gaussian. Different original
scalar subsets may use different coordinate sets, but both
integrals come from this one full selected covariance. No
equality of observer averages is used before multiplying
the genuine current ratio factors. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I G RR Label Block:Type}[Fintype I][DecidableEq I][DecidableEq G]
  [Fintype RR][Fintype Label][DecidableEq Label][DecidableEq Block]
variable (w:Windows I G)(rows:Rows G RR)(y:ℝ)(β:ℂ)
variable (hy:0<y)(hβ:0<β.re)(hCov:(w.cov rows).PosDef)
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)
local notation "Sel"=>ActualOldRatioSelectedImage432 S q H
local instance : Fintype Sel:=Fintype.ofFinite _
variable (Used:Sel→Finset I)(Sat:Finset I)(hSub:∀T,Used T⊆Sat)
local notation "Q"=>y⁻¹•(w.cov rows)⁻¹
variable (F0 W0:∀T:Sel,(↥(Used T)→ℝ)→ℂ)
variable (F W:(↥Sat→ℝ)→ℂ)
variable (a:Label→(↥Sat→ℝ)→ℂ)
local notation "FT" T z=>F0 T z*W0 T z
local notation "FC" T z=>F z*actualOldRatioSubsetWeight432 W a T.val z

/-- The genuine original complete one-cs basis read and original
Weight on each Used T, including its actual ratio factors once,
restrict from the SAME physical original ambient coordinates.
The right side contains the same ratio-omitted observer before
multiplying the selected actual ratio Mayer product. -/
def actualOldRatioSaturatedRestriction432(T:Sel)(z:↥Sat→ℝ):↥(Used T)→ℝ:=
  fun i=>z ⟨i.val,hSub T i.property⟩

variable (hPoint:∀T:Sel,∀z:↥Sat→ℝ,
    FT T (actualOldRatioSaturatedRestriction432 Used Sat hSub T z)=FC T z)
variable (hMP:∀U:Finset I,MeasurePreserving (actualOldRatioUsedAmbientSplit432 U)
  ((volume:Measure (↥U→ℝ)).prod (volume:Measure ({i:I//i∉U}→ℝ))) volume)
variable (hOrigInt:∀T:Sel,Integrable
  (fun p:(↥(Used T)→ℝ)×({i:I//i∉Used T}→ℝ)=>FT T p.1*actualComplexDensity Q β
    (actualOldRatioUsedAmbientSplit432 (Used T) p))
    ((volume:Measure (↥(Used T)→ℝ)).prod (volume:Measure ({i:I//i∉Used T}→ℝ))))
variable (hSatInt:∀T:Sel,Integrable
  (fun p:(↥Sat→ℝ)×({i:I//i∉Sat}→ℝ)=>FC T p.1*actualComplexDensity Q β
    (actualOldRatioUsedAmbientSplit432 Sat p))
    ((volume:Measure (↥Sat→ℝ)).prod (volume:Measure ({i:I//i∉Sat}→ℝ))))

theorem actualOldRatioCommonSaturatedObserverRaw432(T:Sel):
    actualOldNextUsedBasisIntegral432 w rows (Used T) y β (W0 T) (F0 T)=
      actualOldNextUsedBasisIntegral432 w rows Sat y β
        (actualOldRatioSubsetWeight432 W a T.val) F:=by
  unfold actualOldNextUsedBasisIntegral432
  rw [←actualOldRatioFullAmbientObserverIntegral432 w rows (Used T) y β hy hβ hCov
    (fun z=>FT T z) (hMP (Used T)) (hOrigInt T),
    ←actualOldRatioFullAmbientObserverIntegral432 w rows Sat y β hy hβ hCov
      (fun z=>FC T z) (hMP Sat) (hSatInt T)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hp:=hPoint T (actualOldRatioUsedObserverRestrict432 Sat z)
  change FT T (actualOldRatioUsedObserverRestrict432 (Used T) z)=
    FC T (actualOldRatioUsedObserverRestrict432 Sat z) at hp
  rw [hp]

variable (hInt:∀T:Sel,Integrable (fun z:↥Sat→ℝ=>
  FC T z*actualComplexDensity (actualHeldLocalPrecision w rows Sat y) β z))

/-- Complete finite actual sum on one same physical saturated
observer and actual normalized precision, no free hRaw
numerical equality callback. hPoint is the true pointwise
registered original source equality, never bare mean equality. -/
theorem actualOldRatioOriginalSaturatedFullFiberRegroup432:
    (∑T:Sel,actualOldNextUsedBasisIntegral432 w rows (Used T) y β (W0 T) (F0 T))=
      actualOldNextUsedBasisIntegral432 w rows Sat y β
        (fun z=>W z*(∏b:H,Complex.exp
          (∑l∈actualOldRatioFiniteBlockFiber432 S q b.val,a l z)-1)) F:=by
  simp_rw [actualOldRatioCommonSaturatedObserverRaw432 w rows y β hy hβ hCov
    S q H Used Sat hSub F0 W0 F W a hPoint hMP hOrigInt hSatInt]
  exact actualOldRatioSameUsedFullBlockImageRegroup432 w rows Sat y β S q H F W a hInt

end
end Step17Source.Occupied.Marked
