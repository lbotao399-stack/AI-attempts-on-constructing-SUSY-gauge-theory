import Regularity.Lift
import Regularity.ScalarGain

/-!
# Simultaneous realizability of countable families of scalar readings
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


theorem undo (g : SU2) (x y : Fiber) : ⟪fiberAct g⁻¹ x,y⟫_ℂ = ⟪x,fiberAct g y⟫_ℂ := by
  rw [←(fiberAct g).inner_map_map (fiberAct g⁻¹ x) y,←fiber_mul,mul_inv_cancel,fiber_one]

theorem reading_period (X v : Vec → Fiber) (x : Vec) (i : Fin 4) :
    reading X v (x+e i) = reading X v x :=
  synthesis_axis _ x i

variable {ε : ℝ} {X v : Vec → Fiber} {ι : Type*} {W : ι → Vec → Fiber}

def jointly (X v : Vec → Fiber) (W : ι → Vec → Fiber) (x : Vec) : Prop :=
  ∃ u : Fiber, ⟪u,v x⟫_ℂ = reading X v x ∧ ∀ j, ⟪u,W j x⟫_ℂ = reading X (W j) x

theorem jointly_period (X : Vec → Fiber) (p : Test v) (q : ∀ j, Test (W j))
    (x : Vec) (i : Fin 4) : jointly X v W (x+e i) ↔ jointly X v W x := by
  let g := twistRead (axisWinding i) x
  constructor
  · rintro ⟨u,a,b⟩
    refine ⟨fiberAct g⁻¹ u,?_,fun j => ?_⟩
    · rw [undo,←p.seam x i,a,reading_period]
    · rw [undo,←(q j).seam x i,b,reading_period]
  · rintro ⟨u,a,b⟩
    refine ⟨fiberAct g u,?_,fun j => ?_⟩
    · rw [p.seam x i,(fiberAct g).inner_map_map,a,reading_period]
    · rw [(q j).seam x i,(fiberAct g).inner_map_map,b,reading_period]

theorem Weak.jointly_ae [Countable ι] (h : Weak ε X) (p : Test v) (q : ∀ j, Test (W j)) :
    ∀ᵐ x ∂unitMeasure, jointly X v W x := by
  filter_upwards [h.represents p,ae_all_iff.mpr fun j => h.represents (q j)] with x a b
  exact ⟨X x,a.symm,fun j => (b j).symm⟩

#print axioms XuGap.MagneticGrid.Regularity.undo
#print axioms XuGap.MagneticGrid.Regularity.reading_period
#print axioms XuGap.MagneticGrid.Regularity.jointly
#print axioms XuGap.MagneticGrid.Regularity.jointly_period
#print axioms XuGap.MagneticGrid.Regularity.Weak.jointly_ae

end XuGap.MagneticGrid.Regularity
