import Regularity.SpaceIso
import CellKernel

/-!
# The limiting magnetic projector selects the whole weak kernel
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


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

theorem original_operator (ε : ℝ) (v : Vec → Fiber) :
    continuumDirac ε v = D ε v :=
  funext fun z => PiLp.ext fun j => (physical_action ε v z j).symm

theorem original_field (ε : ℝ) {v : Vec → Fiber} (p : Test v) :
    physicalField (dirac_smooth ε p.twice).continuous = cellOf (p.dirac ε) := by
  apply Lp.ext
  filter_upwards [field_eval (dirac_smooth ε p.twice).continuous,cell_eq (p.dirac ε)]
    with z a b
  exact a.trans ((congrFun (original_operator ε v) z).trans b.symm)

theorem projection_weak (s : Selection) : continuumSpace s = weakSpace s.ε := by
  apply Submodule.ext
  intro X
  constructor
  · intro h v p
    rw [←original_field s.ε p]
    exact weak_kernel h p.twice p.seam
  intro h
  obtain ⟨v,⟨p,b,z⟩,_⟩ := (weak_regular _ _).mp ((hilbert_weak _ _).mp h)
  have e : physicalField p.twice.continuous = X := by
    apply Lp.ext
    filter_upwards [field_eval p.twice.continuous,z] with t l w
    exact l.trans w
  rw [←e]
  exact smooth_kernel s p.twice p.seam b

theorem projection_regular (s : Selection) (x : CellSpace) :
    x ∈ continuumSpace s ↔ ∃! v, Test v ∧ harmonic s.ε v ∧ v =ᵐ[unitMeasure] x := by
  rw [projection_weak,hilbert_weak,weak_regular]

theorem weak_four (s : Selection) :
    FiniteDimensional ℂ (weakSpace s.ε) ∧ Module.finrank ℂ (weakSpace s.ε) = 4 := by
  rw [←projection_weak]
  exact continuum_four s

theorem classical_four (s : Selection) :
    FiniteDimensional ℂ (classicalSpace s.ε) ∧ Module.finrank ℂ (classicalSpace s.ε) = 4 := by
  letI := (weak_four s).1
  exact ⟨FiniteDimensional.of_injective (kernelIso s.ε).toLinearMap (kernelIso s.ε).injective,
    (kernelIso s.ε).finrank_eq.trans (weak_four s).2⟩

#print axioms XuGap.MagneticGrid.Regularity.original_operator
#print axioms XuGap.MagneticGrid.Regularity.original_field
#print axioms XuGap.MagneticGrid.Regularity.projection_weak
#print axioms XuGap.MagneticGrid.Regularity.projection_regular
#print axioms XuGap.MagneticGrid.Regularity.weak_four
#print axioms XuGap.MagneticGrid.Regularity.classical_four

end XuGap.MagneticGrid.Regularity
