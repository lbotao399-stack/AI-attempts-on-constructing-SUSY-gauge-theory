import Regularity.Frequency
import Regularity.Torus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differentiate the torus modes in physical coordinates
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


open AddCircle
open Finset

def tone (k : Shift) : Vec →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).smulRight
    (2 * (Real.pi:ℂ) * Complex.I * k i)

def mode (k : Shift) (x : Vec) := mFourier k (wrap x)

theorem tone_apply (k : Shift) (x : Vec) :
    tone k x = ∑ i, 2 * (Real.pi:ℂ) * Complex.I * (k i:ℂ) * (x i:ℂ) := by
  rw [tone,ContinuousLinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,Complex.real_smul]
  ring

theorem tone_axis (k : Shift) (i : Fin 4) :
    tone k (e i) = 2 * (Real.pi:ℂ) * Complex.I * (k i:ℂ) := by
  rw [tone_apply,sum_eq_single i]
  · simp [e]
  · intro j _ h
    simp only [e,Pi.single_eq_of_ne h,Complex.ofReal_zero,mul_zero]
  · simp

theorem tone_bound (k : Shift) : ‖tone k‖ ≤ 8*Real.pi*height k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := height_pos k; positivity) ?_
  intro x
  rw [tone_apply]
  have d (i : Fin 4) : ‖k i‖ ≤ height k := (norm_le_pi_norm k i).trans
    (le_add_of_nonneg_left zero_le_one)
  have b (i : Fin 4) :
      ‖2 * (Real.pi:ℂ) * Complex.I * (k i:ℂ) * (x i:ℂ)‖ ≤ 2*Real.pi*height k*‖x‖ := by
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Complex.norm_two,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
    rw [Complex.norm_intCast, ←Real.norm_eq_abs, Int.norm_cast_real]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (d i) (by positivity))
      (show |x i| ≤ ‖x‖ from (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x i)) (abs_nonneg _) (by have := height_pos k; positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => b i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem mode_exp (k : Shift) (x : Vec) : mode k x = Complex.exp (tone k x) := by
  rw [tone_apply,Complex.exp_sum]
  simp only [mode,mFourier,ContinuousMap.coe_mk,wrap,fourier_coe_apply,Complex.ofReal_one,div_one]

theorem mode_norm (k : Shift) (x : Vec) : ‖mode k x‖ = 1 := by
  simp only [mode,mFourier,ContinuousMap.coe_mk,fourier_apply,norm_prod,
    Circle.norm_coe,prod_const_one]

theorem mode_deriv (k : Shift) (x : Vec) :
    HasFDerivAt (mode k) (mode k x • tone k) x := by
  rw [show mode k = fun y => Complex.exp (tone k y) from funext (mode_exp k)]
  exact ((tone k).hasFDerivAt).cexp

theorem wrap_axis (x : Vec) (i : Fin 4) : wrap (x+e i) = wrap x := by
  funext j
  change ((x j + (e i) j : ℝ):UnitAddCircle) = (x j : UnitAddCircle)
  by_cases q : j=i
  · subst j
    have b : (e i) i = 1 := Pi.single_eq_same _ _
    have p : ((1:ℝ):UnitAddCircle) = 0 := AddCircle.coe_period (1:ℝ)
    rw [b,AddCircle.coe_add,p,add_zero]
  · have b : (e i) j = 0 := Pi.single_eq_of_ne q _
    rw [b,add_zero]

#print axioms XuGap.MagneticGrid.Regularity.tone
#print axioms XuGap.MagneticGrid.Regularity.mode
#print axioms XuGap.MagneticGrid.Regularity.tone_apply
#print axioms XuGap.MagneticGrid.Regularity.tone_axis
#print axioms XuGap.MagneticGrid.Regularity.tone_bound
#print axioms XuGap.MagneticGrid.Regularity.mode_exp
#print axioms XuGap.MagneticGrid.Regularity.mode_norm
#print axioms XuGap.MagneticGrid.Regularity.mode_deriv
#print axioms XuGap.MagneticGrid.Regularity.wrap_axis

end XuGap.MagneticGrid.Regularity
