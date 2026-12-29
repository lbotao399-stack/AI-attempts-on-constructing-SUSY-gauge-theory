import RegularLocal
import RegularPhase

/-!
# A plane wave through the exact transport and the polarized weak test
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
variable {p : EuclideanSpace ℝ (Fin 4)}

theorem regular_scale {z : Vec → ℂ} (a : ContDiff ℝ ∞ z) (b : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => z y • f y) :=
  (isBoundedBilinearMap_smul (𝕜:=ℝ) (𝕜':=ℂ) (E:=Fiber)).contDiff.comp (a.prodMk b)

theorem wave_covariant (ε : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (h : ContDiff ℝ ∞ f) (i : Fin 4) (x : Vec) :
    covariant ε (fun y => diracWave p y • f y) i x =
      diracWave p x • covariant ε f i x +
        (diracWave p x * ((-2 * Real.pi * Complex.I) * (p i:ℂ))) • f x := by
  have d : ContDiff ℝ ∞ (fun y => diracWave p y • f y) := regular_scale (regular_wave p) h
  have a := parallel_derivative ε (regular_two d) i x
  have b := (wave_deriv p x i).smul (parallel_derivative ε (regular_two h) i x)
  simp only [zero_smul,add_zero,parallel_zero] at b
  have c : (fun t => parallel ε (fun y => diracWave p y • f y) i (x,t)) =
      fun t => diracWave p (x+t • e i) • parallel ε f i (x,t) := by
    funext t
    rw [parallel_actual,parallel_actual,map_smul]
  rw [c] at a
  exact a.unique b

theorem wave_dirac (ε : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (h : ContDiff ℝ ∞ f) (x : Vec) :
    continuumDirac ε (fun y => diracWave p y • f y) x =
      diracWave p x • continuumDirac ε f x +
        (-2 * Real.pi * Complex.I) • (diracWave p x • diracSymbol p (f x)) := by
  simp only [dirac_sum,wave_covariant ε p h,map_add,map_smul,
    Finset.sum_add_distrib,diracSymbol,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,smul_smul]
  congr 1
  ring

theorem smooth_spin_test (i : Fin 4) (h : ContDiff ℝ ∞ f) (q : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun x => diracSpin i (f x)) ∧ HasCompactSupport (fun x => diracSpin i (f x)) :=
  ⟨((diracSpin i).restrictScalars ℝ).contDiff.comp h,q.comp_left (map_zero (diracSpin i))⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_scale
#print axioms XuGap.MagneticGrid.wave_covariant
#print axioms XuGap.MagneticGrid.wave_dirac
#print axioms XuGap.MagneticGrid.smooth_spin_test
