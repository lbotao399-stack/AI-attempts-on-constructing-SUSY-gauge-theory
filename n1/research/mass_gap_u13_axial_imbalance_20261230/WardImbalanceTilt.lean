import XuGap.WardImbalanceAnchor
import XuGap.WardImbalanceTrace

/-!
# The actual Pfaffian under a complex constant imbalance
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (hu : gaugeDensity r.beta U ≠ 0) (m : ℝ)

include hu

theorem tilt_square (z : ℂ) :
    weight U (m*Complex.exp z) (m*Complex.exp (-z)) ^ 2 =
      (Complex.exp (z * (indexValue r U:ℂ) / 2) * vacuum U m) ^ 2 := by
  rw [weight_square U hu,ratio_det r U hu,mul_pow,pow_two,← Complex.exp_add,
    vacuum_square U hu,majoranaMatrix,Matrix.det_mul,
    show z*(indexValue r U:ℂ)/2+z*indexValue r U/2 = z*indexValue r U by ring]
  ring

theorem tilt (hm : 0 < m) (z : ℂ) :
    weight U (m*Complex.exp z) (m*Complex.exp (-z)) =
      Complex.exp (z * (indexValue r U:ℂ) / 2) * vacuum U m := by
  let f (t : ℝ) := weight U (m*Complex.exp (t*z)) (m*Complex.exp (-(t*z)))
  let g (t : ℝ) := Complex.exp (t*z * (indexValue r U:ℂ) / 2) * vacuum U m
  have h : f 1 = g 1 := by
    apply same_path
    · exact weight_cont U (by fun_prop) (by fun_prop)
    · unfold g; fun_prop
    · exact fun t _ => tilt_square r U hu m (t*z)
    · exact fun t _ => mul_ne_zero (Complex.exp_ne_zero _)
        (vacuum_nonzero _ _ m r.geometry.even hu hm)
    · simp [f,g,weight_diagonal U m r.geometry.even hu hm]
  simpa only [f,g,Complex.ofReal_one,one_mul] using h

theorem real_tilt (hm : 0 < m) (t : ℝ) :
    (weight U ((m*Real.exp t:ℝ):ℂ) ((m*Real.exp (-t):ℝ):ℂ)).re =
      Real.exp (t * (indexValue r U:ℝ) / 2) * (vacuum U m).re := by
  push_cast
  rw [tilt r U hu m hm]
  have he : ((Real.exp (t * (indexValue r U:ℝ) / 2):ℝ):ℂ) =
      Complex.exp ((t:ℂ) * indexValue r U / 2) := by push_cast; rfl
  rw [← he,Complex.re_ofReal_mul]

#print axioms XuGap.WardImbalance.tilt_square
#print axioms XuGap.WardImbalance.tilt
#print axioms XuGap.WardImbalance.real_tilt

end XuGap.WardImbalance
