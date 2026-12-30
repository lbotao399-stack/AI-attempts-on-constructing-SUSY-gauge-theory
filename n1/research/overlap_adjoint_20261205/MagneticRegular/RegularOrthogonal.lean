import RegularRange

/-!
# The range closure is the entire orthogonal complement of the four smooth modes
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

theorem test_kinetic_core (ε : ℝ) (h : twistedTests) :
    continuumDirac ε h ∈ twistedTests := by
  refine ⟨regular_dirac ε h.property.1,fun x i => ?_⟩
  rw [dirac_sum,dirac_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covariant_seam ε (regular_two h.property.1) h.property.2 j x i,
    ←physical_rotation,spin_rotate,physical_rotation]

theorem image_perp (s : Selection) :
    (LinearMap.range (testDirac s.ε))ᗮ = continuumSpace s := by
  ext x
  rw [Submodule.mem_orthogonal',←weak_iff_fixed]
  constructor
  · exact fun h f a b => h _ (LinearMap.mem_range.mpr ⟨⟨f,a,b⟩,rfl⟩)
  rintro h _ ⟨v,rfl⟩
  exact h _ v.property.1 v.property.2

theorem image_dense (s : Selection) :
    (LinearMap.range (testDirac s.ε)).topologicalClosure = (continuumSpace s)ᗮ := by
  rw [←Submodule.orthogonal_orthogonal_eq_closure,image_perp]

theorem fixed_in_tests {s : Selection} {X : CellSpace} (h : X ∈ continuumSpace s) :
    ∃ f : twistedTests, testColumn f = X ∧ testDirac s.ε f = 0 := by
  obtain ⟨f,⟨a,b,p,t⟩,_⟩ := (fixed_iff_section s X).mp h
  refine ⟨⟨f,a,b⟩,t,?_⟩
  change physicalField (regular_dirac s.ε a).continuous = 0
  apply Lp.ext
  filter_upwards [field_eval (regular_dirac s.ε a).continuous,
    Lp.coeFn_zero (E:=Fiber) (p:=2) (μ:=unitMeasure)] with x q r
  rw [q,r]
  exact PiLp.ext (fun j => p x j)

theorem test_annihilator (s : Selection) (h : ∀ f, ⟪X,testColumn f⟫_ℂ = 0) : X = 0 := by
  have t : weakCell s.ε X := fun f a b => h
    ⟨continuumDirac s.ε f,test_kinetic_core s.ε ⟨f,a,b⟩⟩
  obtain ⟨f,k,_⟩ := fixed_in_tests ((weak_iff_fixed s X).mp t)
  exact inner_self_eq_zero.mp (by simpa only [k] using h f)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.test_kinetic_core
#print axioms XuGap.MagneticGrid.image_perp
#print axioms XuGap.MagneticGrid.image_dense
#print axioms XuGap.MagneticGrid.fixed_in_tests
#print axioms XuGap.MagneticGrid.test_annihilator
