import Regularity.WeakSpace

/-!
# Linearity on the actual smooth twisted sections, before passing to classes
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


variable {u v : Vec → Fiber} {ε : ℝ}

theorem test_zero : Test 0 :=
  ⟨contDiff_const,fun x i => (map_zero (fiberAct (twistRead (axisWinding i) x))).symm⟩

theorem Test.add (p : Test u) (q : Test v) : Test (u+v) := by
  refine ⟨p.smooth.add q.smooth,?_⟩
  intro x i
  simp only [Pi.add_apply,p.seam x i,q.seam x i,map_add]

theorem Test.smul (p : Test u) (c : ℂ) : Test (c • u) := by
  refine ⟨p.smooth.const_smul c,?_⟩
  intro x i
  simp only [Pi.smul_apply,p.seam x i,map_smul]

theorem cell_zero : cellOf test_zero = 0 :=
  Lp.ext ((cell_eq test_zero).trans (Lp.coeFn_zero Fiber 2 unitMeasure).symm)

theorem cell_add (p : Test u) (q : Test v) :
    cellOf (p.add q) = cellOf p + cellOf q := by
  apply Lp.ext
  refine (cell_eq (p.add q)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [cell_eq p,cell_eq q] with x a b
  rw [Pi.add_apply,Pi.add_apply,a,b]

theorem cell_smul (p : Test u) (c : ℂ) :
    cellOf (p.smul c) = c • cellOf p := by
  apply Lp.ext
  refine (cell_eq (p.smul c)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [cell_eq p] with x a
  rw [Pi.smul_apply,Pi.smul_apply,a]

def classicalSpace (ε : ℝ) : Submodule ℂ (Vec → Fiber) where
  carrier := {u | Test u ∧ harmonic ε u}
  zero_mem' := by
    refine ⟨test_zero,(membership test_zero).mp ?_⟩
    rw [cell_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro _ _ ⟨p,h⟩ ⟨q,g⟩
    refine ⟨p.add q,(membership (p.add q)).mp ?_⟩
    rw [cell_add]
    exact Submodule.add_mem _ ((membership p).mpr h) ((membership q).mpr g)
  smul_mem' := by
    rintro c _ ⟨p,h⟩
    refine ⟨p.smul c,(membership (p.smul c)).mp ?_⟩
    rw [cell_smul]
    exact Submodule.smul_mem _ c ((membership p).mpr h)

#print axioms XuGap.MagneticGrid.Regularity.test_zero
#print axioms XuGap.MagneticGrid.Regularity.Test.add
#print axioms XuGap.MagneticGrid.Regularity.Test.smul
#print axioms XuGap.MagneticGrid.Regularity.cell_zero
#print axioms XuGap.MagneticGrid.Regularity.cell_add
#print axioms XuGap.MagneticGrid.Regularity.cell_smul
#print axioms XuGap.MagneticGrid.Regularity.classicalSpace

end XuGap.MagneticGrid.Regularity
