import XuGap.PhysicalSquare
import XuGap.LawTests

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Recovering each original integral directly from the occupied source

The same scalar is attached to the entire ket, including on a
stratum where its empty coefficient is zero.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

def occupiedPhi : Family r := fun U => physicalPhi (reference r.geometry.n) (original U)

def restored : Family r := fun U => times (contact r.geometry.n) (occupiedPhi r U)

theorem phi_source : occupiedPhi r = centeredSource := by
  funext U
  rw [occupiedPhi,phi_unitary r.geometry.even,chart_original]

theorem restored_source : restored r = bareSource := by
  funext U
  rw [restored,phi_source,contact_restore]

theorem phi_reading : FiniteReading r (weighted r (occupiedPhi r)) := by
  rw [phi_source]
  exact centered_source_reading _

theorem restored_reading : FiniteReading r (weighted r (restored r)) := by
  rw [restored_source]
  exact bare_source_reading _

variable (q : XuGap.ActualU1FiniteSourceRequest r)

theorem from_phi (U : r.gaugeConfig) :
    sourceDensity r q U =
      Complex.I ^ q.degree * density r (weighted r (restored r)) q U := by
  rw [← density_original,restored_source,density,density,weighted_apply,weighted_apply,
    phase_bare r,original,field_read,mul_left_comm (Complex.I ^ q.degree),
    ← mul_assoc (Complex.I ^ q.degree),← mul_pow,mul_neg,Complex.I_mul_I,neg_neg,one_pow,one_mul]

theorem integral_from_phi (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) :
    tested r q c S = Complex.I ^ q.degree *
      expectation r (weighted r (restored r)) q c S := by
  rw [tested,expectation,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    simp only [from_phi,mul_left_comm (c U) (Complex.I ^ q.degree)])

theorem original_from_phi :
    XuGap.actualU1SourceFunctional r q = Complex.I ^ q.degree *
      expectation r (weighted r (restored r)) q (fun _ => 1) Set.univ := by
  rw [← tested_univ,integral_from_phi]

#print axioms XuGap.OriginalMeasure.Occupied.phi_source
#print axioms XuGap.OriginalMeasure.Occupied.restored_source
#print axioms XuGap.OriginalMeasure.Occupied.phi_reading
#print axioms XuGap.OriginalMeasure.Occupied.restored_reading
#print axioms XuGap.OriginalMeasure.Occupied.from_phi
#print axioms XuGap.OriginalMeasure.Occupied.integral_from_phi
#print axioms XuGap.OriginalMeasure.Occupied.original_from_phi

end XuGap.OriginalMeasure.Occupied
