import ChargeLimit.SectorMeasure
import ChargeLimit.SectorRecover

/-! No contact convention is left implicit in the measured formula.
Here the input is the literal ordered product of the actual mixed
lattice fields, including arbitrary coincidences. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap

def measured (β : ℝ) (c : SU2 → ℝ) (f : ℂ → ℂ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) :=
  (∫ U, f (index U) * weighted β c (letters Z l x) U ∂gaugeMeasure (N*2)) /
    latticeIntegral (N:=N) β c (fun _ => 1)

theorem measured_integrable (β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    Integrable (fun U => f (index U) * weighted β c (letters Z l x) U)
      (gaugeMeasure (N*2)) := by
  have hs := smooth_literal (N:=N) Z (sites l x)
  simp only [sites_literal] at hs
  exact calculus_integrable β hc hs (Degree.literal Z l x) f

theorem measured_eq (β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    measured β c f Z l x =
      expectation β c (fun U => calculus N k f (letters Z l x U)) :=
  (calculus_expectation β hc (Degree.literal Z l x) f).symm

theorem measured_theta (β : ℝ) (hc : IsCutoff c) (t : ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    measured β c (phase t) Z l x = expectation β c
      (fun U => action N t (letters Z l x U)) := by
  rw [measured_eq β hc]
  simp_rw [calculus_angle (Degree.literal Z l x _)]

theorem measured_sector (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) {j : ℤ} (hj : |j| ≤ 2*(k:ℤ)) :
    measured β c (pick j) Z l x = expectation β c
      (fun U => projector N k j (letters Z l x U)) := by
  rw [measured_eq β hc]
  simp_rw [calculus_sector (Degree.literal Z l x _) hj]

lemma measured_separated (β : ℝ) (c : SU2 → ℝ) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (hx : Function.Injective x) :
    measured β c f Z l x = source β c f Z l x := by
  simp only [measured,source,density,separated Z l hx]

end ChargeLimit.Sector
