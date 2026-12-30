import RegularKernel

/-!
# The unique representative depends complex linearly on the fixed column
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

def modeSection (s : Selection) (x : continuumSpace s) : Vec → Fiber :=
  ((fixed_iff_section s x).mp x.property).choose

theorem section_spec (s : Selection) (x : continuumSpace s) :
    ∃ h : ContDiff ℝ ∞ (modeSection s x), periodicColor (modeSection s x) ∧
      harmonic s.ε (modeSection s x) ∧ physicalField h.continuous = x :=
  ((fixed_iff_section s x).mp x.property).choose_spec.1

theorem section_unit (s : Selection) (x : continuumSpace s) :
    modeSection s x =ᵐ[unitMeasure] (x:CellSpace) := by
  obtain ⟨a,_,_,r⟩ := section_spec s x
  have q := field_eval a.continuous
  rw [r] at q
  exact EventuallyEq.symm q

theorem section_add (s : Selection) (x y : continuumSpace s) :
    modeSection s (x+y) = modeSection s x + modeSection s y := by
  obtain ⟨a,b,_⟩ := section_spec s x
  obtain ⟨c,d,_⟩ := section_spec s y
  obtain ⟨r,v,_⟩ := section_spec s (x+y)
  apply (Continuous.ae_eq_iff_eq volume r.continuous (a.continuous.add c.continuous)).mp
  have p : periodicColor (modeSection s x + modeSection s y) := by
    intro z j
    rw [Pi.add_apply,b,d,Pi.add_apply,map_add]
  apply smooth_ae_periods _ v p
  filter_upwards [section_unit s (x+y), section_unit s x, section_unit s y,
    Lp.coeFn_add (x:CellSpace) (y:CellSpace)] with z w u h k
  rw [w,Pi.add_apply,u,h]
  exact k

theorem section_smul (s : Selection) (x : continuumSpace s) (z : ℂ) :
    modeSection s (z • x) = z • modeSection s x := by
  obtain ⟨a,b,_⟩ := section_spec s x
  obtain ⟨c,d,_⟩ := section_spec s (z • x)
  apply (Continuous.ae_eq_iff_eq volume c.continuous (a.continuous.const_smul z)).mp
  have p : periodicColor (z • modeSection s x) := by
    intro y j
    rw [Pi.smul_apply,b,Pi.smul_apply,map_smul]
  apply smooth_ae_periods _ d p
  filter_upwards [section_unit s (z • x),section_unit s x,Lp.coeFn_smul z (x:CellSpace)]
    with y q r t
  rw [q,Pi.smul_apply,r]
  exact t

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.section_spec
#print axioms XuGap.MagneticGrid.section_unit
#print axioms XuGap.MagneticGrid.section_add
#print axioms XuGap.MagneticGrid.section_smul
