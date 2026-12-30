import Recovered.Sliding

/-! One signed Ward reading for the two varying slots before taking absolute values. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}

open XuGap.MagneticFock947
open scoped ContDiff
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {u : ℝ}


def slope (L : Micro S) (m : ℕ) (x y : MagCoord × MagCoord) (r : ℝ) :=
  testPair L (velocity m x.1 y.1 r) (slide m x.2 y.2 r) +
  testPair L (slide m x.1 y.1 r) (velocity m x.2 y.2 r)

theorem read_cont (h : Even L.side) (f g : ℝ → MagCoord → ℝ)
    (a : ∀ x, Continuous (fun r => f r x)) (b : ∀ x, Continuous (fun r => g r x)) :
    Continuous (fun r => testPair L (f r) (g r)) := by
  simp only [pair_formula h,cellSum]
  apply Continuous.div_const
  apply continuous_const.mul
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((a _).mul (b _)).mul continuous_const

theorem slope_cont (h : Even L.side) (m : ℕ) (x y : MagCoord × MagCoord) :
    Continuous (slope L m x y) :=
  (read_cont h _ _ (velocity_cont m _ _)
    (fun w => continuous_iff_continuousAt.mpr fun _ =>
      (slide_deriv m _ _ w _).continuousAt)).add
    (read_cont h _ _ (fun w => continuous_iff_continuousAt.mpr fun _ =>
      (slide_deriv m _ _ w _).continuousAt) (velocity_cont m _ _))

theorem path_derivative (h : Even L.side) (m : ℕ) (x y : MagCoord × MagCoord) (r : ℝ) :
    HasDerivAt (fun u => testPair L (slide m x.1 y.1 u) (slide m x.2 y.2 u))
      (slope L m x y r) r :=
  pair_variation h _ _ _ _ (fun w => slide_deriv _ _ _ w _) (fun w => slide_deriv _ _ _ w _)

theorem integrated_path (h : Even L.side) (m : ℕ) (x y : MagCoord × MagCoord) :
    (∫ r in (0:ℝ)..1, slope L m x y r) = centerRead L m y - centerRead L m x := by
  have p := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun r _ => path_derivative h m x y r) ((slope_cont h _ _ _).intervalIntegrable _ _)
  have e (x y : MagCoord) : travel x y 1 = y := by rw [travel,one_smul]; abel
  have a (x y : MagCoord) : travel x y 0 = x := by rw [travel,zero_smul,add_zero]
  simpa only [slide,e,a,centerRead] using p

#print axioms XuGap.MagneticGrid.Recovered.slope
#print axioms XuGap.MagneticGrid.Recovered.read_cont
#print axioms XuGap.MagneticGrid.Recovered.slope_cont
#print axioms XuGap.MagneticGrid.Recovered.path_derivative
#print axioms XuGap.MagneticGrid.Recovered.integrated_path

end XuGap.MagneticGrid.Recovered
end
