import Regularity.Identification
import SampledWord

/-!
# Identification with the original gamma matrices and the physical slash
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


theorem physical_action (ε : ℝ) (v : Vec → Fiber) (x : Vec) (j : Fin 3) :
    D ε v x j = physicalSlash j (fun i => covariant ε v i x) := by
  let f := PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) j
  change f (∑ i, G i (covariant ε v i x)) = _
  rw [map_sum]
  rfl

theorem harmonic_iff (ε : ℝ) (v : Vec → Fiber) : harmonic ε v ↔ D ε v = 0 := by
  constructor
  · intro h
    funext x
    exact PiLp.ext fun j => (physical_action ε v x j).trans (h x j)
  intro h x j
  rw [←physical_action,h]
  rfl

theorem weak_regular (ε : ℝ) (X : Vec → Fiber) :
    Weak ε X ↔ ∃! v, Test v ∧ harmonic ε v ∧ v =ᵐ[unitMeasure] X := by
  simp only [harmonic_iff,weak_iff]

#print axioms XuGap.MagneticGrid.Regularity.physical_action
#print axioms XuGap.MagneticGrid.Regularity.harmonic_iff
#print axioms XuGap.MagneticGrid.Regularity.weak_regular

end XuGap.MagneticGrid.Regularity
