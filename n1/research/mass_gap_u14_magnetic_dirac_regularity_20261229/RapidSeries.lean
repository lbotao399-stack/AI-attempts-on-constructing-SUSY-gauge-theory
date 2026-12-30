import Regularity.Modes
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth Fourier synthesis by differentiation in every fixed direction
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability



def synthesis (a : Shift → ℂ) (x : Vec) := ∑' k : Shift, a k * mode k x

def jets (a : Shift → ℂ) (k : Shift) (x : Vec) : Vec →L[ℝ] ℂ :=
  a k • (mode k x • tone k)

variable {a : Shift → ℂ}

theorem mode_term (a : Shift → ℂ) (k : Shift) (x : Vec) :
    HasFDerivAt (fun y => a k * mode k y) (jets a k x) x :=
  (mode_deriv k x).const_mul _

theorem jet_bound (a : Shift → ℂ) (k : Shift) (x : Vec) :
    ‖jets a k x‖ ≤ 8*Real.pi*(‖a k‖*height k^1) := by
  have z := height_pos k
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  simp only [jets,ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul,mode_norm,one_mul,pow_one]
  have b := (tone k).le_of_opNorm_le (tone_bound k) v
  exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq (by ring)

theorem Rapid.series (h : Rapid a) (x : Vec) :
    Summable (fun k => a k * mode k x) := by
  apply Summable.of_norm
  simp only [norm_mul,mode_norm,mul_one]
  exact h.summable.norm

theorem Rapid.jet_sum (h : Rapid a) (x : Vec) : Summable (fun k => jets a k x) :=
  Summable.of_norm_bounded _ ((h.moment 1).mul_left (8*Real.pi)) (fun k => jet_bound a k x)

theorem Rapid.derivative (h : Rapid a) (x : Vec) :
    HasFDerivAt (synthesis a) (∑' k, jets a k x) x :=
  hasFDerivAt_tsum ((h.moment 1).mul_left (8*Real.pi)) (mode_term a)
    (jet_bound a) (h.series 0) x

theorem Rapid.direction (h : Rapid a) (v : Vec) :
    Rapid (fun k => a k * tone k v) := by
  intro r
  obtain ⟨C,p,g⟩ := h (r+1)
  refine ⟨C*(8*Real.pi)*‖v‖,by positivity,?_⟩
  intro k
  have z := height_pos k
  have b := (tone k).le_of_opNorm_le (tone_bound k) v
  rw [norm_mul]
  calc
    _ ≤ ‖a k‖ * (8*Real.pi*height k*‖v‖) * height k^r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (norm_nonneg _)) (by positivity)
    _ = (‖a k‖ * height k^(r+1)) * (8*Real.pi)*‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (g k) (by positivity)) (norm_nonneg _)

theorem Rapid.jet_formula (h : Rapid a) (v x : Vec) :
    fderiv ℝ (synthesis a) x v = synthesis (fun k => a k * tone k v) x := by
  rw [(h.derivative x).fderiv]
  let L := ContinuousLinearMap.apply ℝ ℂ v
  change L (∑' k, jets a k x) = _
  rw [L.map_tsum (h.jet_sum x),synthesis]
  apply tsum_congr
  intro k
  change (jets a k x) v = _
  simp only [jets,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem synthesis_order (n : ℕ) :
    ∀ a : Shift → ℂ, Rapid a → ContDiff ℝ n (synthesis a) := by
  induction n with
  | zero =>
    intro a h
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (h.derivative x).continuousAt
  | succ n ih =>
    intro a h
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (h.derivative x).differentiableAt,by simp,?_⟩
    intro v
    simp_rw [h.jet_formula v]
    exact ih _ (h.direction v)

theorem Rapid.smooth (h : Rapid a) : ContDiff ℝ ∞ (synthesis a) :=
  contDiff_infty.mpr fun n => synthesis_order n _ h

theorem synthesis_axis (a : Shift → ℂ) (x : Vec) (i : Fin 4) :
    synthesis a (x+e i) = synthesis a x := by simp only [synthesis,mode,wrap_axis]

#print axioms XuGap.MagneticGrid.Regularity.synthesis
#print axioms XuGap.MagneticGrid.Regularity.jets
#print axioms XuGap.MagneticGrid.Regularity.mode_term
#print axioms XuGap.MagneticGrid.Regularity.jet_bound
#print axioms XuGap.MagneticGrid.Regularity.Rapid.series
#print axioms XuGap.MagneticGrid.Regularity.Rapid.jet_sum
#print axioms XuGap.MagneticGrid.Regularity.Rapid.derivative
#print axioms XuGap.MagneticGrid.Regularity.Rapid.direction
#print axioms XuGap.MagneticGrid.Regularity.Rapid.jet_formula
#print axioms XuGap.MagneticGrid.Regularity.synthesis_order
#print axioms XuGap.MagneticGrid.Regularity.Rapid.smooth
#print axioms XuGap.MagneticGrid.Regularity.synthesis_axis

end XuGap.MagneticGrid.Regularity
