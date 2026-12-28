import Mathlib
set_option maxHeartbeats 2000000
namespace XuGap.ActualMagneticStripMoments
noncomputable section
open scoped BigOperators

abbrev Displacement := ℤ × ℤ × ℤ × ℤ

def length (z:Displacement) : ℝ :=
  (z.1.natAbs:ℝ)+z.2.1.natAbs+z.2.2.1.natAbs+z.2.2.2.natAbs

def axisEnvelope (c:ℝ) (m:ℕ) (z:ℤ) : ℝ :=
  (1+(z.natAbs:ℝ))^m * Real.exp (-c*(z.natAbs:ℝ))

theorem axisEnvelope_nonneg (c:ℝ) (m:ℕ) (z:ℤ) : 0≤axisEnvelope c m z := by
  unfold axisEnvelope; positivity

theorem axisEnvelope_summable (c:ℝ) (hc:0<c) (m:ℕ) : Summable (axisEnvelope c m) := by
  let q:=Real.exp (-c)
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hn : Summable (fun n:ℕ=>(n:ℝ)^m*q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by simpa [Real.norm_eq_abs,abs_of_pos hq0] using hq1)
  have hn' := ((summable_nat_add_iff 1).mpr hn).mul_right q⁻¹
  have hmain : Summable (fun n:ℕ=>(1+(n:ℝ))^m * Real.exp (-c*(n:ℝ))) := by
    apply hn'.congr
    intro n
    push_cast
    rw [pow_succ,mul_assoc,mul_assoc, mul_inv_cancel₀ hq0.ne',mul_one,add_comm (n:ℝ) 1]
    congr 1
    unfold q
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [axisEnvelope] using hmain

theorem fourAxisEnvelope_summable (c:ℝ) (hc:0<c) (m:ℕ) :
    Summable (fun z:Displacement=>axisEnvelope c m z.1*
      (axisEnvelope c m z.2.1*(axisEnvelope c m z.2.2.1*axisEnvelope c m z.2.2.2))) := by
  have h := axisEnvelope_summable c hc m
  have hn : Summable (fun z:ℤ=>‖axisEnvelope c m z‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (axisEnvelope_nonneg c m _)] using h
  have h2 := summable_mul_of_summable_norm hn hn
  have hn2 : Summable (fun z:ℤ×ℤ=>‖axisEnvelope c m z.1*axisEnvelope c m z.2‖) := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (axisEnvelope_nonneg c m _) (axisEnvelope_nonneg c m _))]
    exact h2
  have h3 := summable_mul_of_summable_norm hn hn2
  have hn3 : Summable (fun z:ℤ×ℤ×ℤ=>‖axisEnvelope c m z.1*(axisEnvelope c m z.2.1*axisEnvelope c m z.2.2)‖) := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (axisEnvelope_nonneg c m _) (mul_nonneg (axisEnvelope_nonneg c m _) (axisEnvelope_nonneg c m _)))]
    exact h3
  exact summable_mul_of_summable_norm hn hn3

/-- Absolute polynomial moments of genuine strip-decaying
four-dimensional Fourier coefficients. No finite period enters. -/
theorem strip_majorant_summable (c:ℝ) (hc:0<c) (m:ℕ) :
    Summable (fun z:Displacement=>(1+length z)^m*Real.exp (-c*length z)) := by
  apply Summable.of_nonneg_of_le (fun z=>by
    unfold length; positivity) _ (fourAxisEnvelope_summable c hc m)
  intro z
  let a:ℝ:=z.1.natAbs
  let b:ℝ:=z.2.1.natAbs
  let d:ℝ:=z.2.2.1.natAbs
  let e:ℝ:=z.2.2.2.natAbs
  have ha:0≤a:=by positivity
  have hb:0≤b:=by positivity
  have hd:0≤d:=by positivity
  have he:0≤e:=by positivity
  have hprod : 1+(a+b+d+e)≤(1+a)*(1+b)*(1+d)*(1+e) := by
    calc
      _≤(1+a+b+d)*(1+e):=by nlinarith [mul_nonneg (by linarith : 0≤a+b+d) he]
      _≤((1+a+b)*(1+d))*(1+e):=mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (by linarith : 0≤a+b) hd]) (by positivity)
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg ha hb]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+(a+b+d+e)) hprod m
  change (1+(a+b+d+e))^m*Real.exp (-c*(a+b+d+e)) ≤
    ((1+a)^m*Real.exp (-c*a))*(((1+b)^m*Real.exp (-c*b))*(((1+d)^m*Real.exp (-c*d))*((1+e)^m*Real.exp (-c*e))))
  have heq : -c*(a+b+d+e)=(-c*a)+(-c*b)+(-c*d)+(-c*e) := by ring
  rw [heq,Real.exp_add,Real.exp_add,Real.exp_add]
  simp only [mul_pow] at hp
  have h := mul_le_mul_of_nonneg_right hp (by positivity : 0≤Real.exp (-c*a)*Real.exp (-c*b)*Real.exp (-c*d)*Real.exp (-c*e))
  convert h using 1
  ring

variable {E:Type*} [NormedAddCommGroup E]

/-- Once the actual uniform analytic strip is evaluated by shifting the
Fourier contour, every polynomial moment at a smaller exponential rate
is summable with a uniform majorant. -/
theorem strip_weighted_kernel_summable (K:Displacement→E) (a c C:ℝ) (hc:a<c)
    (hK:∀ z,‖K z‖≤C*Real.exp (-c*length z)) (m:ℕ) :
    Summable (fun z=> (1+length z)^m*Real.exp (a*length z)*‖K z‖) := by
  apply Summable.of_nonneg_of_le (fun z=>by unfold length; positivity) _
    ((strip_majorant_summable (c-a) (sub_pos.mpr hc) m).mul_left C)
  intro z
  have hh := mul_le_mul_of_nonneg_left (hK z) (by unfold length; positivity :
      0≤(1+length z)^m*Real.exp (a*length z))
  have he : - (c-a)*length z = a*length z + (-c*length z) := by ring
  rw [he,Real.exp_add]
  convert hh using 1
  ring

theorem strip_weighted_kernel_bound (K:Displacement→E) (a c C:ℝ) (hc:a<c)
    (hK:∀ z,‖K z‖≤C*Real.exp (-c*length z)) (m:ℕ) :
    (∑' z, (1+length z)^m*Real.exp (a*length z)*‖K z‖)≤
      C*(∑' z:Displacement,(1+length z)^m*Real.exp (-(c-a)*length z)) := by
  have hs := strip_weighted_kernel_summable K a c C hc hK m
  have hmajor := strip_majorant_summable (c-a) (sub_pos.mpr hc) m
  rw [←hmajor.tsum_mul_left]
  apply hs.tsum_le_tsum _ (hmajor.mul_left C)
  intro z
  have hh:=mul_le_mul_of_nonneg_left (hK z) (by unfold length; positivity :
    0≤(1+length z)^m*Real.exp (a*length z))
  have he : -(c-a)*length z=a*length z+(-c*length z) := by ring
  rw [he,Real.exp_add]
  convert hh using 1
  ring

end
end XuGap.ActualMagneticStripMoments

#print axioms XuGap.ActualMagneticStripMoments.axisEnvelope_nonneg
#print axioms XuGap.ActualMagneticStripMoments.axisEnvelope_summable
#print axioms XuGap.ActualMagneticStripMoments.fourAxisEnvelope_summable
#print axioms XuGap.ActualMagneticStripMoments.strip_majorant_summable
#print axioms XuGap.ActualMagneticStripMoments.strip_weighted_kernel_summable
#print axioms XuGap.ActualMagneticStripMoments.strip_weighted_kernel_bound
