import RegularLinear

/-!
# The smooth kernel with its original pointwise vector space structure has complex dimension four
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

def modeMap (s : Selection) : continuumSpace s →ₗ[ℂ] (Vec → Fiber) where
  toFun := modeSection s
  map_add' := section_add s
  map_smul' := fun z x => section_smul s x z

theorem modeMap_injective (s : Selection) : Function.Injective (modeMap s) := by
  intro x y h
  have t := section_unit s x
  rw [show modeSection s x = modeSection s y from h] at t
  exact Subtype.ext (Lp.ext (t.symm.trans (section_unit s y)))

theorem smooth_space (s : Selection) (f : Vec → Fiber) :
    f ∈ LinearMap.range (modeMap s) ↔
      ContDiff ℝ ∞ f ∧ periodicColor f ∧ harmonic s.ε f := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,p,q,_⟩ := section_spec s x
    exact ⟨a,p,q⟩
  rintro ⟨a,p,t⟩
  let x : continuumSpace s := ⟨physicalField a.continuous,smooth_kernel s (regular_two a) p t⟩
  obtain ⟨b,c,_,w⟩ := section_spec s x
  exact ⟨x,cell_unique b.continuous a.continuous c p w⟩

theorem twice_space (s : Selection) (f : Vec → Fiber) :
    f ∈ LinearMap.range (modeMap s) ↔
      ContDiff ℝ 2 f ∧ periodicColor f ∧ harmonic s.ε f := by
  rw [smooth_space]
  exact ⟨fun ⟨a,b,c⟩ => ⟨regular_two a,b,c⟩,fun ⟨a,b,c⟩ => ⟨smooth_improvement s a b c,b,c⟩⟩

theorem smooth_four (s : Selection) :
    FiniteDimensional ℂ (LinearMap.range (modeMap s)) ∧
    finrank ℂ (LinearMap.range (modeMap s)) = 4 :=
  ⟨(modeMap s).finiteDimensional_range,
    (LinearMap.finrank_range_of_inj (modeMap_injective s)).trans (continuum_four s).2⟩

theorem weak_twice (s : Selection) (X : CellSpace) :
    weakCell s.ε X ↔
      ∀ g : Vec → Fiber, ∀ h : ContDiff ℝ 2 g, periodicColor g →
        ⟪X,physicalField (dirac_smooth s.ε h).continuous⟫_ℂ = 0 :=
  ⟨fun h _ b c => weak_kernel ((weak_iff_fixed _ _).mp h) b c,
   fun h f a p => h f (regular_two a) p⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.modeMap_injective
#print axioms XuGap.MagneticGrid.smooth_space
#print axioms XuGap.MagneticGrid.twice_space
#print axioms XuGap.MagneticGrid.smooth_four
#print axioms XuGap.MagneticGrid.weak_twice
