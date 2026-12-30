import OsRealClaim

/-!
# Continuous regularization of the real-time phase at the origin
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

theorem clock_norm (t : ℝ) (z : ℂ) : ‖clock t z‖ = ‖z‖ := by
  rw [clock,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re]

theorem clock_zero (z : ℂ) : clock 0 z = z := by simp [clock]

theorem clock_one (t : ℝ) : clock t 1 = 1 := by simp [clock]

theorem clock_mul (s t : ℝ) (z : ℂ) :
    clock s z * clock t z = clock (s+t) z * z := by
  unfold clock
  rw [mul_mul_mul_comm,← Complex.exp_add,Complex.ofReal_add]
  rw [show -(s:ℂ) * Complex.I * (Real.log ‖z‖ : ℂ) +
         -(t:ℂ) * Complex.I * (Real.log ‖z‖ : ℂ) =
         -((s:ℂ) + t) * Complex.I * (Real.log ‖z‖ : ℂ) from by ring]
  ring

theorem clock_star (t : ℝ) (z : ℂ) :
    star (clock t z) * clock t z = star z * z := by
  change conj (clock t z) * clock t z = conj z * z
  rw [Complex.conj_mul',Complex.conj_mul',clock_norm]

theorem clock_joint : Continuous (fun x : ℝ × ℂ => clock x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p.2 = 0
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have e : clock p.1 p.2 = 0 := by rw [h,clock,zero_mul]
    simp only [e,sub_zero,clock_norm]
    have v : Tendsto (fun x : ℝ × ℂ => ‖x.2‖) (𝓝 p) (𝓝 ‖p.2‖) :=
      (continuous_snd.norm.continuousAt).tendsto
    simpa only [h,norm_zero] using v
  · unfold clock
    have a : ContinuousAt (fun x : ℝ × ℂ => Real.log ‖x.2‖) p :=
      continuous_snd.norm.continuousAt.log (norm_ne_zero_iff.mpr h)
    exact continuous_snd.continuousAt.mul (Complex.continuous_exp.continuousAt.comp
      (((Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).neg.mul
        continuousAt_const).mul (Complex.continuous_ofReal.continuousAt.comp a)))

theorem clock_continuous (t : ℝ) : Continuous (clock t) :=
  clock_joint.comp (continuous_const.prodMk continuous_id)

#print axioms OsReflection.clock_norm
#print axioms OsReflection.clock_zero
#print axioms OsReflection.clock_one
#print axioms OsReflection.clock_mul
#print axioms OsReflection.clock_star
#print axioms OsReflection.clock_joint
#print axioms OsReflection.clock_continuous
end OsReflection
