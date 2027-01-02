import OrbitRetained
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Norm separability of integrable Fock insertions on the tagged orbit

Give the finite sweep labels the discrete topology locally. Its Borel
sets agree with the full measurable space used in the actual tag measure.
The gauge fields and all the real and group coordinates of the tags
retain their original topologies and measurable structures.
-/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
namespace Paper.Occupied
open YM YM.Lattice YM.CF YM.CF.Fock YM.CF.Tulip YM.CF.Spire YM.CF.Skye YM.CF.Scree
open MeasureTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
attribute [local instance] opCStarAlgebra

theorem orbit_countablyGenerated (n : Side) : MeasurableSpace.CountablyGenerated (Orbit n) := by
  letI : TopologicalSpace (Sweep n) := ⊥
  letI : DiscreteTopology (Sweep n) := ⟨rfl⟩
  letI : BorelSpace (Sweep n) := ⟨borel_eq_top_of_discrete.symm⟩
  exact BorelSpace.countablyGenerated

theorem city_separable (n : Side) : MeasureTheory.IsSeparable (city n) := by
  letI := orbit_countablyGenerated n
  infer_instance

theorem orbit_L1_secondCountable (n : Side) :
    SecondCountableTopology (Lp (FC (Single n)) 1 (city n)) := by
  letI := city_separable n
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact Lp.SecondCountableTopology

theorem orbit_L1_separable (n : Side) :
    SeparableSpace (Lp (FC (Single n)) 1 (city n)) := by
  letI := orbit_L1_secondCountable n
  infer_instance

end
end Paper.Occupied
