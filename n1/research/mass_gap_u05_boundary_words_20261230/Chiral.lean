import BoundaryWords.OrderedPair
import LatticeDag.TwistedReal

/-! The two chiralities of the bare bilinear are related by one fixed link reflection. The raw plus field is the pinned field of lattice P. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped BigOperators
variable {i j : Slot n}
open LatticeDag.Symmetry LatticeGap.Xi
variable {x : Site n} {a : ℝ} {α : Fin 4} {y : Fin 3}

def gluino (α : Fin 4) (y : Fin 3) : Raw := FreeAlgebra.ι ℂ (Letter.gluino [] α,y)

theorem plus_expr :
    plusRaw = (1/2:ℂ) • ∑ y, (gluino 1 y * gluino 0 y - gluino 0 y * gluino 1 y) := by
  unfold plusRaw
  rw [LatticeDag.Xi.plus_matrix,LatticeDag.Xi.plus_sum]
  rfl

theorem reflected_first (y : Fin 3) :
    LatticeDag.Symmetry.refl 1 (gluino 0 y) = -gluino 2 y := by
  rw [gluino,refl_ι,reflFactor_gluino,Fin.sum_univ_four]
  simp [spin_table,spinTable,GaussianInt.toComplex_def,phase,LatticeDag.Symmetry.sign,gluino]

theorem reflected_second (y : Fin 3) :
    LatticeDag.Symmetry.refl 1 (gluino 1 y) = -gluino 3 y := by
  rw [gluino,refl_ι,reflFactor_gluino,Fin.sum_univ_four]
  simp [spin_table,spinTable,GaussianInt.toComplex_def,phase,LatticeDag.Symmetry.sign,gluino]

theorem opposite_expr :
    LatticeDag.Symmetry.refl 1 plusRaw = (1/2:ℂ) • ∑ y,
      (gluino 2 y * gluino 3 y - gluino 3 y * gluino 2 y) := by
  rw [plus_expr,map_smulₛₗ]
  have c : starRingEnd ℂ (1/2:ℂ) = 1/2 := by rw [map_div₀,map_one,← one_add_one_eq_two,map_add,map_one]
  simp only [c,map_sum,map_sub,refl_mul,reflected_first,reflected_second,neg_mul_neg]

#print axioms BoundaryWords.gluino
#print axioms BoundaryWords.plus_expr
#print axioms BoundaryWords.reflected_first
#print axioms BoundaryWords.reflected_second
#print axioms BoundaryWords.opposite_expr

end BoundaryWords
end
