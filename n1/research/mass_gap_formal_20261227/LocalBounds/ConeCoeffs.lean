import LocalBounds.ConeFibre
import LocalBounds.ScalarRead

/-!
# The finite set of coefficient identities used by D2

The same four complex columns determine the real quadratic form,
its transforms, and arbitrary pairs of complex current readings.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace ENNReal
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

def Compose.realCoeffs (v : D2.V) : Column4 := fun i => v i

def Compose.complexCoeffs (v : D2.Dir) : Column4 :=
  fun i => (v.1 i : ℂ) + Complex.I * v.2 i

def Compose.shellCoeffs (E : ℝ) (n : ℕ) (v w u t : D2.Dir) (c : ℂ) (p : Four) : Column4 :=
  fun i => readProfile E n p *
    (D2.freq (nullFreq p) v * complexCoeffs w i +
      (c * D2.freq (nullFreq p) u) * complexCoeffs t i)

theorem Compose.real_coeffs_measurable : Measurable realCoeffs :=
  measurable_pi_lambda _ (fun i => Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))

theorem Compose.freq_continuous (x : D2.V) : Continuous (fun p => nullFreq p x) := by
  change Continuous (fun p : Four => p.1 * (Spectral.split x).1 +
    ⟪(Spectral.split x).2,p.2⟫_ℝ)
  exact (continuous_fst.mul continuous_const).add (continuous_const.inner continuous_snd)

theorem Compose.complex_freq_measurable (v : D2.Dir) :
    Measurable (fun p => D2.freq (nullFreq p) v) :=
  ((Complex.continuous_ofReal.comp (freq_continuous v.1)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (freq_continuous v.2)))).measurable

theorem Compose.shell_coeffs_measurable (E : ℝ) (n : ℕ) (v w u t : D2.Dir) (c : ℂ) :
    Measurable (shellCoeffs E n v w u t c) := by
  apply measurable_pi_lambda
  intro i
  exact (read_profile_measurable E n).mul
    (((complex_freq_measurable v).mul measurable_const).add
      ((measurable_const.mul (complex_freq_measurable u)).mul measurable_const))

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

theorem Compose.real_response (v : D2.V) (y : Fin 4 → B) :
    response (realCoeffs v) y = tangent y v := by
  simp only [response,realCoeffs,tangent_apply,Complex.coe_smul]

theorem Compose.complex_response (w : D2.Dir) (y : Fin 4 → B) :
    response (complexCoeffs w) y = D2.amplitude (tangent y) w := by
  simp only [response,complexCoeffs,D2.amplitude,tangent_apply,Finset.smul_sum,add_smul,
    mul_smul,Complex.coe_smul,Finset.sum_add_distrib]

theorem Compose.shell_response (E : ℝ) (n : ℕ) (v w u t : D2.Dir) (c : ℂ) (p : Four)
    (y : Fin 4 → B) :
    response (shellCoeffs E n v w u t c p) y =
      readProfile E n p •
        (D2.freq (nullFreq p) v • D2.amplitude (tangent y) w +
          (c * D2.freq (nullFreq p) u) • D2.amplitude (tangent y) t) := by
  rw [← complex_response,← complex_response]
  simp only [response,shellCoeffs,Finset.smul_sum,add_smul,mul_smul,smul_add,Finset.sum_add_distrib]

theorem Compose.scalar_response (w y : Column4) : response w y = linearTest w y := rfl

theorem Compose.zero_response (y : Fin 4 → B) : response 0 y = 0 := by
  simp [response]

#print axioms XuGap.Compose.real_coeffs_measurable
#print axioms XuGap.Compose.freq_continuous
#print axioms XuGap.Compose.complex_freq_measurable
#print axioms XuGap.Compose.shell_coeffs_measurable
#print axioms XuGap.Compose.real_response
#print axioms XuGap.Compose.complex_response
#print axioms XuGap.Compose.shell_response
#print axioms XuGap.Compose.scalar_response
#print axioms XuGap.Compose.zero_response
end XuGap
