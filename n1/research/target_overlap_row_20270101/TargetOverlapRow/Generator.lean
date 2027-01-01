import TargetOverlapRow.Symmetric

/-! The original generator −iσ/2 is the target path with parameter −t/2. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix

theorem scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {v : E} (h : HasDerivAt F v 0) :
    HasDerivAt (fun t : ℝ => F ((-1/2) * t)) ((-1/2:ℝ) • v) 0 := by
  have k : HasDerivAt (fun t : ℝ => (-1/2) * t) (-1/2) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul (-1/2:ℝ)
  have h' : HasDerivAt F v ((fun t : ℝ => (-1/2) * t) 0) := by simpa
  exact h'.scomp 0 k

theorem generator (a : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (arc a ((-1/2) * t)).val i j)
      (-Complex.I / 2 * pauli a i j) 0 := by
  have h := scaled (arc_deriv a i j)
  refine h.congr_deriv ?_
  rw [← Complex.coe_smul, smul_eq_mul]
  push_cast
  ring

theorem physical_tangent (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3)
    (U : GaugeField (N * 2)) (β : ℝ) (hc : IsCutoff c) (h : wilsonWeight β c U ≠ 0) :
    HasDerivAt (fun t : ℝ => overlap (opposite N)
      (fermionLinks (turnLink (fineSite x, μ) a ((-1/2)*t) U)))
      ((-1/2:ℝ) • overlapSlope (opposite N) (fermionLinks U) (x, μ) a) 0 :=
  scaled (fine_direction x μ a U β hc h)

end
end TargetOverlapRow

#print axioms TargetOverlapRow.scaled
#print axioms TargetOverlapRow.generator
#print axioms TargetOverlapRow.physical_tangent
