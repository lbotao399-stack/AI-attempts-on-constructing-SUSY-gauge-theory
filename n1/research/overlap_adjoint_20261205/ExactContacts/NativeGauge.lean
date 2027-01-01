import ExactContacts.Seams
import ExactContacts.JointFour
import ExactContacts.Sheets
import FineBilinear
import ProbeMass

/-!
# Matching the Wilson, overlap and gauge operators

The comparison uses the periodic spin phase one and the magnetic
transition only. It includes the plaquettes on the double seam.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

theorem magnetic_step (U : Config n) (i : Fin 4) :
    fineShift (seam U) 1 i = Magnetic.shift U i := by
  ext x y
  simp only [fineShift,Magnetic.shift,Pi.one_apply,Complex.ofReal_one,one_mul,seam_eq]

theorem magnetic_kernel_eq (U : Config n) :
    fineKernel (seam U) 1 = Magnetic.wilsonH U := by
  simp only [fineKernel,Magnetic.wilsonH,Magnetic.wilsonLap,Magnetic.wilsonDiff,magnetic_step]

theorem overlap_eq (U : Config n) : magneticOverlap U = Magnetic.overlap U := by
  rw [magneticOverlap,magnetic_kernel_eq]
  rfl

theorem gauge_eq (β : ℝ) (U : Config n) :
    twistedGauge β U = Magnetic.gaugeDensity β U := by
  simp only [twistedGauge,planeWeight,Magnetic.gaugeDensity,square_eq]

omit [NeZero n] in
theorem unit_site (x : Site n) : fraction x = unitSite x := by
  funext i
  fin_cases i <;> rfl

omit [NeZero n] in
theorem physical_rows (p q : Point n) : List.ofFn (massRows p q) = massList p q := by
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl

end ExactContacts.Marked
