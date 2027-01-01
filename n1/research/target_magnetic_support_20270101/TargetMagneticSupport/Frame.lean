import TargetMagneticSupport.Energy

/-! Any unitary periodic translations furnish a Wilson frame with the article's spin matrices. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open YM.CF YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

def periodic (U : GaugeField N) (u : ∀ i, periodicHopping U i ∈ unitary _) :
    WilsonFrame (Component N) :=
  { frame adjointHom U 0 with
    T := periodicHopping U
    shiftU := u
    spins := fun i j => by
      change Commute (spin N (Fin 3) (gammaOp i)) _
      rw [spin_is]
      exact spin_periodicHopping _ _ _
    signs := fun i => by
      change Commute (spin N (Fin 3) grading) _
      rw [spin_is]
      exact spin_periodicHopping _ _ _ }

theorem wilson_eq (U : GaugeField N) (u : ∀ i, periodicHopping U i ∈ unitary _) :
    (periodic U u).H0 = periodicWilson U := by
  change -1 + ∑ i, (1 - (1/2:ℝ) • (periodicHopping U i + star (periodicHopping U i)) +
    spin N (Fin 3) (gammaOp i) * ((1/2:ℝ) • (periodicHopping U i - star (periodicHopping U i)))) = _
  simp only [spin_is]
  rfl

theorem chir_eq (U : GaugeField N) (u : ∀ i, periodicHopping U i ∈ unitary _) :
    (periodic U u).chir = onSpin gammaFive := spin_is _

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.periodic
#print axioms TargetMagneticSupport.wilson_eq
#print axioms TargetMagneticSupport.chir_eq
