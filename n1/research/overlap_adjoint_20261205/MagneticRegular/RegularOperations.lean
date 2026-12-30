import RegularFour

/-!
# Complex linearity of the covariant action on smooth magnetic columns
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

theorem periodic_add (p : periodicColor f) (q : periodicColor g) :
    periodicColor (f+g) := by
  intro x i
  rw [Pi.add_apply,p,q,Pi.add_apply,map_add]

theorem periodic_scale (p : periodicColor f) (z : ℂ) : periodicColor (z • f) := by
  intro x i
  rw [Pi.smul_apply,p,Pi.smul_apply,map_smul]

theorem covariant_add (ε : ℝ) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (i : Fin 4) (x : Vec) :
    covariant ε (f+g) i x = covariant ε f i x + covariant ε g i x := by
  have d := parallel_derivative ε (regular_two (a.add b)) i x
  have t := (parallel_derivative ε (regular_two a) i x).add
    (parallel_derivative ε (regular_two b) i x)
  simp only [parallel_actual,Pi.add_apply,map_add] at d t
  exact d.unique t

theorem covariant_scale (ε : ℝ) (a : ContDiff ℝ ∞ f) (i : Fin 4) (x : Vec) (z : ℂ) :
    covariant ε (z • f) i x = z • covariant ε f i x := by
  have d := parallel_derivative ε (v:=z • f) (regular_two (regular_scale contDiff_const a)) i x
  have t := (parallel_derivative ε (regular_two a) i x).const_smul z
  simp only [parallel_actual,Pi.smul_apply,map_smul] at d t
  exact d.unique t

theorem dirac_add (ε : ℝ) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    continuumDirac ε (f+g) = continuumDirac ε f + continuumDirac ε g := by
  funext x
  simp only [dirac_sum,covariant_add ε a b,map_add,Finset.sum_add_distrib,Pi.add_apply]

theorem dirac_scale (ε : ℝ) (a : ContDiff ℝ ∞ f) (z : ℂ) :
    continuumDirac ε (z • f) = z • continuumDirac ε f := by
  funext x
  simp only [dirac_sum,covariant_scale ε a,map_smul,Finset.smul_sum,Pi.smul_apply]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.periodic_add
#print axioms XuGap.MagneticGrid.periodic_scale
#print axioms XuGap.MagneticGrid.covariant_add
#print axioms XuGap.MagneticGrid.covariant_scale
#print axioms XuGap.MagneticGrid.dirac_add
#print axioms XuGap.MagneticGrid.dirac_scale
