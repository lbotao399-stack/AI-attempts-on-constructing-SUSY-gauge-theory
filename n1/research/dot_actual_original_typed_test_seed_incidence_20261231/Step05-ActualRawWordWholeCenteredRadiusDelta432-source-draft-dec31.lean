import ActualThreeListBranchPathAllOutput432
import Mathlib.Tactic

/-! Actual raw-coordinate resolved physical word depends on the held
gauge only through its literal jointGaugeWord: the whole centered
phase/contact/reverse operation is linear. Nothing here separately
normal-orders markers, removes -6 twice or takes products of means.
The fitted external profile and physical normalization are retained
once as actual scalar prefactor supplied by caller. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {N:ℕ+}

theorem actualWholeRawCentered_smul432 (q:ℂ)(A:Paper.Grassmann N):
    actualWholeRawCentered N (q • A)=q • actualWholeRawCentered N A:=by
  simp [actualWholeRawCentered,actualCenteredAuthor,originalCenteredFirstList,map_smul]

theorem actualWholeRawCentered_sub432 (A B:Paper.Grassmann N):
    actualWholeRawCentered N (A-B)=actualWholeRawCentered N A-actualWholeRawCentered N B:=by
  simp [actualWholeRawCentered,actualCenteredAuthor,originalCenteredFirstList,map_sub]

theorem actualRawWordWholeCenteredFactor432
    (marks:List (RawPhysicalMark N))(U:Paper.GaugeField (N*2))(q:ℂ):
    actualWholeRawCentered N (q • rawPhysicalWord N marks U)=
      (q*jointGaugeWord N marks U) • actualWholeRawCentered N (heldSpinWord N marks):=by
  rw [rawPhysicalWord_eq,smul_smul,actualWholeRawCentered_smul432]

theorem actualRawInputExteriorRadius_smul432 {T:Type*}[LinearOrder T][Fintype T]
    (r:ℝ)(q:ℂ)(F:ExteriorAlgebra ℂ (T→₀ℂ)):
    actualInputExteriorRadius r (q • F)=‖q‖*actualInputExteriorRadius r F:=by
  unfold actualInputExteriorRadius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [map_smul,smul_eq_mul,norm_mul]
  ring

/-- Exact fixed physical gauge-word difference on the same raw
spin roster and common actual profile. Both supplied scalar q
values are the actual external physical fit/normalization on
the same coordinate word, not independent mean coefficients. -/
theorem actualRawWordWholeCenteredRadiusDelta432
    (marks:List (RawPhysicalMark N))(U V:Paper.GaugeField (N*2))
    (q₁ q₂:ℂ)(r:ℝ):
    actualInputExteriorRadius r
      (actualWholeRawCentered N (q₁ • rawPhysicalWord N marks U)-
       actualWholeRawCentered N (q₂ • rawPhysicalWord N marks V))=
      ‖q₁*jointGaugeWord N marks U-q₂*jointGaugeWord N marks V‖*
        actualInputExteriorRadius r (actualWholeRawCentered N (heldSpinWord N marks)):=by
  rw [actualRawWordWholeCenteredFactor432,actualRawWordWholeCenteredFactor432,
    ←sub_smul,actualRawInputExteriorRadius_smul432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRawWordWholeCenteredRadiusDelta432
