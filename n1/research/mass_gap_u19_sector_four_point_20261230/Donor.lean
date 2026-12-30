import SectorFourth.Propagator
import XuGap.ActualMicroscopicRowsU01

/-! Match the ordered U01 spin matrices after writing the spatial coordinates with opposite sign. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualMicroscopicRowsU01

def physical (y : Position) : Position := ![y 0,-y 1,-y 2,-y 3]

def spin (p a : Bool) : Fin 4 :=
  if p then (if a then 1 else 0) else (if a then 3 else 2)

def donorEntry (y : Position) (i j : Fin 4) : ℂ :=
  ∑ μ : Fin 4, (physical y μ : ℂ) * (gammaSpin (μ - 1) * (-chargeSpin)) i j

theorem physical_mass (y : Position) : mass2 (physical y) = mass2 y := by
  change (y 0)^2 + (-y 1)^2 + (-y 2)^2 + (-y 3)^2 = _
  simp [mass2]

theorem charge_inverse : chargeSpin * (-chargeSpin) = 1 := by
  rw [chargeSpin_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

#print axioms SectorFourth.physical
#print axioms SectorFourth.spin
#print axioms SectorFourth.donorEntry
#print axioms SectorFourth.physical_mass
#print axioms SectorFourth.charge_inverse

end SectorFourth
end
