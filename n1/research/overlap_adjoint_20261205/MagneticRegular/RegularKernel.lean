import RegularDescent

/-!
# Exact equality of the weak kernel, the grid limit and the smooth twisted harmonic columns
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

theorem unique_weak_section (ε : ℝ) (X : CellSpace) :
    weakCell ε X →
      ∃! f : Vec → Fiber, ∃ h : ContDiff ℝ ∞ f,
        periodicColor f ∧ harmonic ε f ∧ physicalField h.continuous = X := by
  intro t
  obtain ⟨v,a,b,c⟩ := weak_cell_mode t
  have p := extension_periodic a b
  have r := extension_descends a.continuous b
  refine ⟨v,⟨a,p,c,r⟩,?_⟩
  rintro f ⟨h,w,_,e⟩
  exact cell_unique h.continuous a.continuous w p (e.trans r.symm)

theorem weak_iff_fixed (s : Selection) (X : CellSpace) :
    weakCell s.ε X ↔ X ∈ continuumSpace s := by
  refine ⟨fun h => ?_,fixed_weak⟩
  obtain ⟨f,⟨a,p,v,r⟩,_⟩ := unique_weak_section _ _ h
  rw [←r]
  exact smooth_kernel s (regular_two a) p v

theorem fixed_iff_section (s : Selection) (X : CellSpace) :
    X ∈ continuumSpace s ↔
      ∃! f : Vec → Fiber, ∃ h : ContDiff ℝ ∞ f,
        periodicColor f ∧ harmonic s.ε f ∧ physicalField h.continuous = X := by
  refine ⟨fun h => unique_weak_section _ _ (fixed_weak h),?_⟩
  rintro ⟨f,⟨a,p,t,r⟩,_⟩
  rw [←r]
  exact smooth_kernel s (regular_two a) p t

theorem smooth_improvement (s : Selection) (a : ContDiff ℝ 2 f)
    (p : periodicColor f) (q : harmonic s.ε f) : ContDiff ℝ ∞ f := by
  obtain ⟨v,⟨b,c,_,e⟩,_⟩ := (fixed_iff_section _ _).mp (smooth_kernel s a p q)
  rwa [←cell_unique b.continuous a.continuous c p e]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unique_weak_section
#print axioms XuGap.MagneticGrid.weak_iff_fixed
#print axioms XuGap.MagneticGrid.fixed_iff_section
#print axioms XuGap.MagneticGrid.smooth_improvement
