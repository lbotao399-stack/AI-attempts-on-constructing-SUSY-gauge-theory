import XuGap.ActualD01SpectralProjection
import XuGap.ActualU2GaugeMass
import Mathlib.Tactic.Module

/-! The ordinary physical source and the unscaled centered source on the
same positive sea. All identities use the native overlap matrix. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

def Active (β : ℝ) (U : Config n) (m : ℝ) : Prop :=
  gaugeDensity β U ≠ 0 ∧ 0 < m ∧ m ≤ 1

def raw (U : Config n) (m : ℝ) : Op n := (massive U m)⁻¹
def center (U : Config n) (m : ℝ) : Op n := raw U m * (1 - overlap U)

variable {β m : ℝ} {U : Config n} (h : Active β U m)

include h in
theorem left_inverse : raw U m * massive U m = 1 :=
  (inverse_two_sided _ (massive_positive_isUnit β U h.1 m h.2.1)).1

include h in
theorem right_inverse : massive U m * raw U m = 1 :=
  (inverse_two_sided _ (massive_positive_isUnit β U h.1 m h.2.1)).2

include h in
theorem contact : raw U m = 1 + ((1-m:ℝ):ℂ) • center U m := by
  have t := left_inverse h
  rw [massive,mul_add,mul_smul_comm,mul_one,mul_smul_comm] at t
  rw [center,mul_sub,mul_one,← t]
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  module

include h in
theorem circle :
    overlap U + star (overlap U) = inverseEnergy U + inverseEnergy U := by
  rw [inverseEnergy,actual_overlap_circle β U h.1]
  module

include h in
theorem complement :
    (1 - overlap U) * star (1 - overlap U) = 1 - inverseEnergy U := by
  rw [star_sub,star_one]
  calc
    _ = 1 - (overlap U + star (overlap U)) + overlap U * star (overlap U) := by noncomm_ring
    _ = _ := by rw [circle h,← actual_overlap_normal β U h.1,inverseEnergy]; abel

theorem mass_split (U : Config n) (m : ℝ) :
    massive U m = overlap U + (m:ℂ) • (1 - overlap U) := by
  rw [massive,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem mass_star (U : Config n) (m : ℝ) :
    star (massive U m) = star (overlap U) + (m:ℂ) • (1 - star (overlap U)) := by
  rw [mass_split,star_add,star_smul,star_sub,star_one]
  simp

#print axioms XuGap.SeaRows.Active
#print axioms XuGap.SeaRows.raw
#print axioms XuGap.SeaRows.center
#print axioms XuGap.SeaRows.left_inverse
#print axioms XuGap.SeaRows.right_inverse
#print axioms XuGap.SeaRows.contact
#print axioms XuGap.SeaRows.circle
#print axioms XuGap.SeaRows.complement
#print axioms XuGap.SeaRows.mass_split
#print axioms XuGap.SeaRows.mass_star

end XuGap.SeaRows
