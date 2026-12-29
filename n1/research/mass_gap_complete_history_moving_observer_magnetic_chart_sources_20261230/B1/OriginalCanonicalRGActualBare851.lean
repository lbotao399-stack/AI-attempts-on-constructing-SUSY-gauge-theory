import XuGap.OriginalCanonicalRGSource851
import XuGap.CenteredEquation

/-! Genuine U02 original massless finite exterior read, imported as the
existing exact CenteredEquation and SourceExterior donors. The mathematical
PhysicalIntegral.restored_source/phi_source supplies the contact restoration
identification; this module does not rebuild that larger dependency. -/
noncomputable section
namespace XuGap.OriginalCanonicalRGSource851
open XuGap
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied

variable {n : ℕ} [NeZero n] {J : Type}

theorem original_U02_retained_blade (U : Config n)
    (P : Test J →ₗ[ℂ] Test (Slot n)) {d : ℕ} (f : Fin d → Test J) :
    canonical P (original U) (ExteriorAlgebra.ιMulti ℂ d f) =
      fieldWord U masslessTuning d (P ∘ f) := by
  rw [canonical_blade]
  exact field_read U masslessTuning (P ∘ f)

theorem original_U02_retained_empty (U : Config n)
    (P : Test J →ₗ[ℂ] Test (Slot n)) :
    canonical P (original U) 1 = vacuum U masslessTuning := by
  rw [canonical_empty]
  exact original_empty

theorem original_U02_weighted_retained_blade (U : Config n)
    (P : Test J →ₗ[ℂ] Test (Slot n)) {d : ℕ} (f : Fin d → Test J) (w : ℂ) :
    canonical P (w • original U) (ExteriorAlgebra.ιMulti ℂ d f) =
      w * fieldWord U masslessTuning d (P ∘ f) := by
  rw [canonical_smul]
  -- Both sides use one and the same actual original bare weight.
  change w * canonical P (original U) (ExteriorAlgebra.ιMulti ℂ d f) = _
  rw [original_U02_retained_blade]

end XuGap.OriginalCanonicalRGSource851
end
#print axioms XuGap.OriginalCanonicalRGSource851.original_U02_retained_blade
#print axioms XuGap.OriginalCanonicalRGSource851.original_U02_retained_empty
#print axioms XuGap.OriginalCanonicalRGSource851.original_U02_weighted_retained_blade
