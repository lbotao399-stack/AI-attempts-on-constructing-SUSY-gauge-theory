import RegularOperations

/-!
# The smooth periodic core and the range of its kinetic operator
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}
open Module Submodule
variable {s : Selection} {X : CellSpace}

def twistedTests : Submodule ℂ (Vec → Fiber) where
  carrier := {f | ContDiff ℝ ∞ f ∧ periodicColor f}
  zero_mem' := ⟨contDiff_const,fun _ _ => (map_zero _).symm⟩
  add_mem' := fun h k => ⟨h.1.add k.1,periodic_add h.2 k.2⟩
  smul_mem' := fun z _ h => ⟨regular_scale contDiff_const h.1,periodic_scale h.2 z⟩

theorem physical_add (a : Continuous f) (b : Continuous g) :
    physicalField (a.add b) = physicalField a + physicalField b := by
  apply Lp.ext
  filter_upwards [field_eval (a.add b),field_eval a,field_eval b,
    Lp.coeFn_add (physicalField a) (physicalField b)] with x q l r t
  rw [q,t,Pi.add_apply,l,r]

theorem physical_scale (a : Continuous f) (z : ℂ) :
    physicalField (a.const_smul z) = z • physicalField a := by
  apply Lp.ext
  filter_upwards [field_eval (a.const_smul z),field_eval a,Lp.coeFn_smul z (physicalField a)]
    with x q l t
  rw [q,t,Pi.smul_apply,l]

def testColumn : twistedTests →ₗ[ℂ] CellSpace where
  toFun h := physicalField h.property.1.continuous
  map_add' h k := physical_add h.property.1.continuous k.property.1.continuous
  map_smul' z h := physical_scale h.property.1.continuous z

def testDirac (ε : ℝ) : twistedTests →ₗ[ℂ] CellSpace where
  toFun h := physicalField (regular_dirac ε h.property.1).continuous
  map_add' h k := by
    rw [←physical_add]
    apply Lp.ext
    filter_upwards [field_eval (regular_dirac ε (h+k).property.1).continuous,
      field_eval ((regular_dirac ε h.property.1).continuous.add
        (regular_dirac ε k.property.1).continuous)] with x p q
    rw [p,q]
    exact congrFun (dirac_add ε h.property.1 k.property.1) _
  map_smul' z h := by
    rw [RingHom.id_apply,←physical_scale]
    apply Lp.ext
    filter_upwards [field_eval (regular_dirac ε (z • h).property.1).continuous,
      field_eval ((regular_dirac ε h.property.1).continuous.const_smul z)] with x p q
    rw [p,q]
    exact congrFun (dirac_scale ε h.property.1 z) _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.physical_add
#print axioms XuGap.MagneticGrid.physical_scale
