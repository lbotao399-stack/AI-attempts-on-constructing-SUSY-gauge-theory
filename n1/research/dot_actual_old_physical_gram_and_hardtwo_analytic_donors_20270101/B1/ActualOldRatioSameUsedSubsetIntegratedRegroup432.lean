import ActualOldRatioOptionalUnitProvenanceInsert432
import ActualOldRatioOriginalEndpointGraphRead432
import ActualOldRatioSelectedBlockRosterQuotient432

/-! Actual original finite ratio subset resummation on ONE
complete physical Used marginal, only after each actual
nonempty selected subset has the same true numerical
observer apart from its original current ratio product.
The actual original subset Used may be smaller; its
nested physical marginal rebind to the one color-complete
Used is required. The scalar product is not reweighted or
sampled independently. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 Step17Source.Occupied.HardTwo MeasureTheory
open XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
noncomputable section
variable {I G RR L:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype RR]
  [DecidableEq L]
variable (w:Windows I G)(rows:Rows G RR)(Used:Finset I)(y:ℝ)(β:ℂ)
variable (S:Finset L)
local notation "U"=>↥Used
local notation "ρ" z=>actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z
variable (F Weight:(U→ℝ)→ℂ)
variable (a:L→(U→ℝ)→ℂ)
local notation "m" l z=>Complex.exp(a l z)-1
def actualOldRatioSubsetWeight432(T:Finset L)(z:U→ℝ):ℂ:=
  Weight z*(∏l∈T,m l z)

variable (hInt:∀T∈S.powerset.erase ∅,Integrable
  (fun z:U→ℝ=>F z*actualOldRatioSubsetWeight432 Weight a T z*ρ z))

/-- Exact actual normalized complex Used basis read. All
nonempty subsets of the fixed physical color block carry
their original ratio factors once, and same actual F/Weight
and same true used precision. No per-subset independence. -/
theorem actualOldRatioSameUsedSubsetRegroup432:
    (∑T∈S.powerset.erase ∅,actualOldNextUsedBasisIntegral432
      w rows Used y β (actualOldRatioSubsetWeight432 Weight a T) F)=
      actualOldNextUsedBasisIntegral432 w rows Used y β
        (fun z=>Weight z*(Complex.exp(∑l∈S,a l z)-1)) F:=by
  classical
  unfold actualOldNextUsedBasisIntegral432
  rw [←integral_finset_sum _ hInt]
  apply integral_congr_ae
  filter_upwards [] with z
  have he:∀T:Finset L,F z*actualOldRatioSubsetWeight432 Weight a T z*ρ z=
      (F z*Weight z*ρ z)*(∏l∈T,m l z):=by
    intro T;unfold actualOldRatioSubsetWeight432;ring
  simp_rw [he]
  rw [←Finset.mul_sum,←actualOldNonemptyMayerSubset432,
    actualOldMayerNonemptyExpEq432]
  ring

/-- Original subset coefficients may have different scalar
Used types. A genuine original nested marginal/read
receipt identifies each actual raw term with the same
color-complete domain above; the original coefficient
is not replaced by a guessed sup or a fresh chart.
Neither the quotient nor this algebra asserts the receipt
from equal physical support alone. -/
variable (Raw:Finset L→ℂ)
variable (hRaw:∀T∈S.powerset.erase ∅,Raw T=
    actualOldNextUsedBasisIntegral432 w rows Used y β
      (actualOldRatioSubsetWeight432 Weight a T) F)

theorem actualOldRatioOriginalSubsetRegroup432:
    (∑T∈S.powerset.erase ∅,Raw T)=
      actualOldNextUsedBasisIntegral432 w rows Used y β
        (fun z=>Weight z*(Complex.exp(∑l∈S,a l z)-1)) F:=by
  rw [Finset.sum_congr rfl hRaw]
  exact actualOldRatioSameUsedSubsetRegroup432 w rows Used y β S F Weight a hInt

/-- Finite nonempty ratio block contributes ONLY this
numeric factor after the actual regrouping. In a different
physical signed chart, full scalar block exponent equality
is sufficient (not individual selected ratio factors).
Anti-linear counterpart follows from complex β conjugation
and the actual whole exterior integrated transport. -/
theorem actualOldRatioGroupedWeightEq432(a':L→(U→ℝ)→ℂ)
    (hA:∀z,(∑l∈S,a' l z)=∑l∈S,a l z)(z:U→ℝ):
    Weight z*(Complex.exp(∑l∈S,a' l z)-1)=
      Weight z*(Complex.exp(∑l∈S,a l z)-1):=by rw [hA]

end
end Step17Source.Occupied.Marked
