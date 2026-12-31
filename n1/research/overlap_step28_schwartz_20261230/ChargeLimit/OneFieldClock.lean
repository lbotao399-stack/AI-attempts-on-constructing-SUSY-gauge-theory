import ChargeLimit.OneFieldBalance
import ChargeLimit.Quadratic
import ChargeLimit.ProbeRank

/-! Include the clock in the same equation budget. Twice its real part is a complex row of mixed bidegree. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Monomials

def clockRow (m : Word → ℂ) : Formula := fun z y _ _ =>
  2 * (Ward.vacuumTest m z y:ℂ)

lemma clock_zero : clockRow m z y w 1 = 0 ↔ Ward.vacuumTest m z y = 0 := by
  simp [clockRow]

lemma two_re (x : ℂ) : 2 * (x.re:ℂ) = x + star x := by
  rw [Complex.star_def,Complex.add_conj]
  push_cast
  ring

theorem clock_shape (V : Kinematics T) : Row (clockRow (vacuumNumber V)) := by
  obtain ⟨a,b,c,d,h⟩ := Cells.trace_quad V
  refine (Monomials.mixed (a + star a) (b + star c) (c + star b) (d + star d) 0).congr ?_
  intro z y w t
  rw [clockRow,Ward.vacuum_eval]
  have he : Cells.trace V z y =
      (z * star z * a + z * star y * b + y * star z * c + y * star y * d).re :=
    h ![z,y,w]
  rw [he,two_re]
  simp only [star_add,star_mul',star_star]
  ring

end ChargeLimit.OneField
