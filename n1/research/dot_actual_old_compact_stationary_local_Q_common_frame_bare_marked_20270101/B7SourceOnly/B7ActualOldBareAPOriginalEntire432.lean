import B7ActualOldBareAPFaceTraceContinuous432
import B7ActualOldOriginalBareFamilyAPMatch432

/-! Original finite A/P bare denominator actual entire continuation from
literal actual bounded face trace and existing admitted physical integrability.
No uniform retained volume bound. Source-only. -/
noncomputable section
namespace B7ActualOldBarePartition
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag LatticeDag.Energy

theorem actual_original_bareA_entire (g:Geometry):
    Differentiable ℂ (bareEntireA (n:=g.n)):=
  actual_bareA_entire actual_faceTrace_continuous.measurable (actual_faceCollar_weight_integrable g)

theorem actual_original_bareP_entire (g:Geometry):
    Differentiable ℂ (bareEntireP (n:=g.n)):=
  actual_bareP_entire actual_magneticFaceTrace_continuous.measurable (actual_magneticFaceCollar_weight_integrable g)

theorem actual_original_bareFamilyA_entire (fam:CouplingFamily)(i N:ℕ):
    Differentiable ℂ (actualBareFamilyA fam i N):=
  actual_original_bareA_entire ((fam.tr fam.lo).lattice i N)

theorem actual_original_bareFamilyP_entire (fam:CouplingFamily)(i N:ℕ):
    Differentiable ℂ (actualBareFamilyP fam i N):=
  actual_original_bareP_entire ((fam.tr fam.lo).lattice i N)

end B7ActualOldBarePartition
