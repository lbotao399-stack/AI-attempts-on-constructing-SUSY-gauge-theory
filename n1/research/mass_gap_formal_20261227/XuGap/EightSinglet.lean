import XuGap.ColourOrbit
import XuGap.EightPoint
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A nonvanishing gauge-invariant insertion in the finite theory

All eight fermion coordinates are at one site. Haar averaging over
the common colour frame gives a singlet. This does not change the
integral. The assertion is for the bare coincident observable at a
finite regulator and carries no limiting operator normalization.
-/

noncomputable section
open Matrix Equiv MeasureTheory Set
namespace XuGap

variable {n : ℕ} [NeZero n]

def eightInFrame (U : BoxGauge n) (u : GaugeSU) : ℂ :=
  orderedInsertion (originSplit n) (majoranaMatrix U 0) (rotatedRows n u)

def eightSinglet (U : BoxGauge n) : ℂ :=
  ∫ u, eightInFrame U u ∂linkHaar

theorem eightInFrame_continuous (n : ℕ) [NeZero n] :
    Continuous (Function.uncurry (eightInFrame (n := n))) := by
  have hc : Continuous (fun U : BoxGauge n => majoranaMatrix U 0) :=
    continuous_slice_link majoranaMatrix majoranaMatrix_continuous 0
  exact orderedInsertion_continuous (originSplit n) (hc.comp continuous_fst)
    ((rotatedRows_continuous n).comp continuous_snd)

theorem eightSinglet_continuous (n : ℕ) [NeZero n] : Continuous (eightSinglet (n := n)) := by
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := linkHaar)
      (eightInFrame_continuous n) isCompact_univ

theorem eightInFrame_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (u : GaugeSU) :
    eightInFrame (gaugeChange g U) u = eightInFrame U (u * g 0) := by
  have h := orderedInsertion_gauge (originSplit n) g U 0 (rotatedRows n u * fullGauge g)
  rw [Matrix.mul_assoc, fullGauge_transpose, unitary.mul_star_self_of_mem (fullGauge_unitary g),
    Matrix.mul_one, rotatedRows_gauge] at h
  exact h

theorem eightSinglet_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    eightSinglet (gaugeChange g U) = eightSinglet U := by
  unfold eightSinglet
  simp only [eightInFrame_gauge]
  exact integral_mul_right_eq_self _ _

def eightSingletMean (n : ℕ) [NeZero n] (β : ℝ) : ℂ :=
  (∫ U, (gaugeDensity β U : ℂ) * eightSinglet U ∂boxHaar n) / (majoranaPartition n β : ℂ)

theorem eightSingletMean_eq (n : ℕ) [NeZero n] (β : ℝ) :
    eightSingletMean n β =
      sourceMean (originSplit n) β (fun _ => 1) (fun _ => eightRows n) := by
  let f := fun (U : BoxGauge n) (u : GaugeSU) => (gaugeDensity β U : ℂ) * eightInFrame U u
  have hc : Continuous (Function.uncurry f) :=
    (Complex.continuous_ofReal.comp ((gaugeDensity_continuous β).comp continuous_fst)).mul
      (eightInFrame_continuous n)
  have hi : Integrable (Function.uncurry f) ((boxHaar n).prod linkHaar) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (u : GaugeSU) : (∫ U, f U u ∂boxHaar n) / (majoranaPartition n β : ℂ) =
      sourceMean (originSplit n) β (fun _ => 1) (fun _ => eightRows n) := by
    simpa only [sourceMean, sourceDensity, eightRows, f, eightInFrame, mul_one] using
      rotatedRows_mean _ (originSplit n) β u
  calc
    _ = (∫ U, ∫ u, f U u ∂linkHaar ∂boxHaar n) / (majoranaPartition n β : ℂ) := by
        simp only [eightSingletMean, eightSinglet, f, integral_const_mul]
    _ = _ := by
        rw [integral_integral_swap hi, ← integral_div]
        simp only [he]
        simp

theorem eightSingletMean_ne (hn : Even n) (β : ℝ) : eightSingletMean n β ≠ 0 := by
  rw [eightSingletMean_eq]
  exact eightRows_mean_ne hn β

end XuGap

#print axioms XuGap.eightInFrame_continuous
#print axioms XuGap.eightSinglet_continuous
#print axioms XuGap.eightInFrame_gauge
#print axioms XuGap.eightSinglet_gauge
#print axioms XuGap.eightSingletMean_eq
#print axioms XuGap.eightSingletMean_ne
