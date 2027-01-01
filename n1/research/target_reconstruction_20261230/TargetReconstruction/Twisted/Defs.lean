import Paper.Step03

/-!
# The partition function with one unit of 't Hooft flux: definitions

`twistedIntegral` is the partition function `Z_P` on the lattice of `Paper.Target`: the formula of `latticeIntegral` for the observable `1`, with the sign `-1` at one plaquette of each plane parallel to the axes 1, 2 and with a periodic gluino. `partitionA`, `partitionP` are the two partition functions, normalized alike.
The header of `Statements/EnergyOnLattice.lean` says why this is the ensemble P of the notes. `TargetReconstruction/Twisted/Nonneg.lean` proves `0 ≤ partitionP`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Paper
open scoped ComplexOrder
noncomputable section

/-! ## The ensemble P -/

section Twisted
variable {N : ℕ+}

/-- The element `-1` of the center. -/
def minusOne : SU2 := ⟨-1, by simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, Matrix.det_neg]⟩

/-- One unit of flux in the plane of the first two axes: the sign `-1` at one corner of each such plane. -/
def fluxSign (x : Lattice N) (i j : Fin 4) : SU2 := if i = 0 ∧ j = 1 ∧ x 0 = 0 ∧ x 1 = 0 then minusOne else 1

/-- As `wilsonWeight`, with the flux. -/
def twistedWeight (β : ℝ) (c : SU2 → ℝ) (U : GaugeField N) : ℝ :=
  ∏ p : Lattice N × Fin 4 × Fin 4, if p.2.1 < p.2.2 then
    Real.exp (β/2 * (trace (fluxSign p.1 p.2.1 p.2.2 * plaquette U p.1 p.2.1 p.2.2).val).re) * c (fluxSign p.1 p.2.1 p.2.2 * plaquette U p.1 p.2.1 p.2.2) else 1

/-- As `hopping`, without the sign at the seam: the gluino is periodic on all axes. -/
def periodicHopping (U : GaugeField N) (i : Fin 4) : FieldOp N :=
  of fun p q => if p.1 + unitStep i = q.1 then (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * adjoint (U (p.1,i)) p.2.2 q.2.2 else 0

/-- As `wilson`. -/
def periodicWilson (U : GaugeField N) : FieldOp N :=
  -1 + ∑ i, ((1 - (1/2:ℝ) • (periodicHopping U i + star (periodicHopping U i))) + onSpin (gamma i) * ((1/2:ℝ) • (periodicHopping U i - star (periodicHopping U i))))

open scoped Matrix.Norms.L2Operator in
/-- As `overlap`. -/
def periodicOverlap (U : GaugeField N) : FieldOp N :=
  (1/2:ℝ) • (1 + onSpin gammaFive * cfc Real.sign (onSpin gammaFive * periodicWilson U))

/-- `Z_P`, not normalized. The formula is that of `latticeIntegral` for the observable `1`. -/
def twistedIntegral (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  ∫ U : GaugeField (N*2), twistedWeight β c U * berezin (gaussian (onSpin chargeConj * periodicOverlap (fermionLinks U))) ∂gaugeMeasure (N*2)

end Twisted

/-- `Z_A`. The constant `massIntegral N` fixes the orientation of the gluino variables; it depends on the number of sites only. -/
def partitionA (N : ℕ+) (c : SU2 → ℝ) (β : ℝ) : ℝ := (latticeIntegral (N := N) β c (fun _ => 1) / massIntegral N).re

/-- `Z_P`, with the same constant. -/
def partitionP (N : ℕ+) (c : SU2 → ℝ) (β : ℝ) : ℝ := (twistedIntegral N β c / massIntegral N).re

theorem partitionA_pos (N : ℕ+) {c : SU2 → ℝ} (h : IsCutoff c) (β : ℝ) : 0 < partitionA N c β :=
  (Complex.lt_def.1 ((step03 (N := N)).2.2.1 β c h).2.1).1

end
end TargetReconstruction
