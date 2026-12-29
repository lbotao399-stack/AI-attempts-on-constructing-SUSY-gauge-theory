import RegularPeriod
import RegularChain
import RegularLocal

/-!
# The original covariant difference on a finite sum of pulled tests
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

theorem covariant_pulls (ε : ℝ) (s : Finset Shift) (a : ContDiff ℝ ∞ f)
    (i : Fin 4) (x : Vec) :
    covariant ε (fun y => ∑ k ∈ s, colorPull k f y) i x =
      ∑ k ∈ s, covariant ε (colorPull k f) i x := by
  have h : ContDiff ℝ ∞ (fun y => ∑ k ∈ s, colorPull k f y) :=
    ContDiff.sum fun k _ => regular_pull k a
  have w := parallel_derivative ε (regular_two h) i x
  have t := HasDerivAt.sum (u:=s)
    (A:=fun k r => parallel ε (colorPull k f) i (x,r))
    (A':=fun k => covariant ε (colorPull k f) i x)
    (fun k _ => parallel_derivative ε (regular_two (regular_pull k a)) i x)
  simp only [parallel_actual,map_sum] at w t
  exact w.unique t

theorem dirac_pulls (ε : ℝ) (s : Finset Shift) (a : ContDiff ℝ ∞ f) (x : Vec) :
    continuumDirac ε (fun y => ∑ k ∈ s, colorPull k f y) x =
      ∑ k ∈ s, colorPull k (continuumDirac ε f) x := by
  rw [dirac_sum]
  simp only [covariant_pulls ε s a,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    (dirac_sum ε (colorPull k f) x).symm.trans (congrFun (pull_dirac ε k a) x)

theorem dirac_local (ε : ℝ) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    {x : Vec} (h : f =ᶠ[𝓝 x] g) :
    continuumDirac ε f x = continuumDirac ε g x := by
  rw [dirac_sum,dirac_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (diracSpin i) (covariant_local ε a b h i)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.covariant_pulls
#print axioms XuGap.MagneticGrid.dirac_pulls
#print axioms XuGap.MagneticGrid.dirac_local
