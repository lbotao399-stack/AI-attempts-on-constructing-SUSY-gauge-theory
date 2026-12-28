import D4Bridge.WavedTest

/-! Explicit Fourier gain, with the positive translation phase. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000


def coordinateTest (j : Fin 4) (f : SpaceTest) : SpaceTest :=
  Complex.I • SchwartzMap.pderivCLM ℂ (EuclideanSpace.single j (1:ℝ)) f

theorem single_slope (j : Fin 4) (k x : Momentum) :
    HasLineDerivAt ℝ (offsetPhase k) ((↑(k j) * Complex.I) * offsetPhase k x)
      x (EuclideanSpace.single j (1:ℝ)) := by
  have h := ((((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (k j:ℂ)).const_add
    (⟪x,k⟫_ℝ:ℂ)).mul_const Complex.I).cexp
  unfold HasLineDerivAt offsetPhase
  simp only [inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left,
    conj_trivial,one_mul,mul_one,Complex.ofReal_add,Complex.ofReal_mul]
  simpa [mul_comm] using h

theorem gain_once (j : Fin 4) (f : SpaceTest) (k : Momentum) :
    testPhase (coordinateTest j f) k = (k j:ℂ) * testPhase f k := by
  let P := ((k j:ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ
  have h := schwartz_ibp volume f P (offsetPhase_smooth k).continuous
    (fun x => le_of_eq (show ‖offsetPhase k x‖ = 1 by simp [offsetPhase,Complex.norm_exp]))
    (single_slope j k)
  simp only [P,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul] at h
  unfold testPhase coordinateTest
  simp only [SchwartzMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [← neg_neg (∫ x, _),← h]
  ring_nf
  simp [Complex.I_sq]

def sixTest (j : Fin 4) (f : SpaceTest) : SpaceTest :=
  (coordinateTest j)^[6] f

theorem gain_six (j : Fin 4) (f : SpaceTest) (k : Momentum) :
    testPhase (sixTest j f) k = (k j:ℂ)^6 * testPhase f k := by
  have h (r : ℕ) : testPhase ((coordinateTest j)^[r] f) k = (k j:ℂ)^r * testPhase f k := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply',gain_once,ih,pow_succ]
      ring
  exact h 6

#print axioms XuGap.NativeSchwartz.coordinateTest
#print axioms XuGap.NativeSchwartz.single_slope
#print axioms XuGap.NativeSchwartz.gain_once
#print axioms XuGap.NativeSchwartz.sixTest
#print axioms XuGap.NativeSchwartz.gain_six
end XuGap.NativeSchwartz
