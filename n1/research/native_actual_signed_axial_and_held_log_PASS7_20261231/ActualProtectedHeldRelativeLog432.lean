import ActualClipAsinPhysicalRebind432
import ActualFrameExpScalarAndChord432
import ActualChronologicalPhysicalHeldChart432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Isolated literal held-coordinate inverse. Candidate source; no replay.
No abstract chart inverse or Gaussian assumption. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-- Removable scalar identity in exactly the original interval-integral convention.
The proof also includes r=0: neither side divides by sin r. -/
theorem actualClipAsinFactor_sin_mul (r : ℝ) (hr : 0 ≤ r)
    (hcap : r < Real.pi / 2) :
    actualClipAsinFactor (Real.sin r ^ 2) * Real.sin r = r := by
  rw [actualClipAsinFactor_eq_scalar]
  exact ScalarFTC.actualClipAsinFactorScalar_sin_mul r hr hcap

/-- The actual frame's color basis is reverse of the compact q-vector.
The branch is only asserted to be a log on the protected positive cap. -/
def actualProtectedRelativeLog3 (u : SU2) : Fin 3 → ℝ :=
  fun c => actualClipAsinFactor (actualClipNormSq u) *
    (![actualClipVector u 2, actualClipVector u 1, actualClipVector u 0] : Fin 3 → ℝ) c

theorem actualClipVector_frame (v : Fin 3 → ℝ) :
    actualClipVector (actualFrameExpGroup v) =
      ![actualFrameSincSeries (∑i,v i^2)*v 2,
        actualFrameSincSeries (∑i,v i^2)*v 1,
        actualFrameSincSeries (∑i,v i^2)*v 0] := by
  unfold actualClipVector
  rw [actualFrameExpGroupMatrix, actualFrameExpQuat]
  ext i
  fin_cases i <;> simp [quat,Complex.mul_re,Complex.mul_im]

/-- Actual positive chart inverse, including the identity coordinate. -/
theorem actualProtectedRelativeLog3_exp (v : Fin 3 → ℝ)
    (hcap : Real.sqrt (∑i,v i^2) < Real.pi / 2) :
    actualProtectedRelativeLog3 (actualFrameExpGroup v) = v := by
  let s := ∑i,v i^2
  let r := Real.sqrt s
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hr : r^2=s := Real.sq_sqrt hs
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hcap' : r < Real.pi/2 := hcap
  have hre : (fundamental (actualFrameExpGroup v) 0 0).re = Real.cos r := by
    rw [actualFrameExpGroupMatrix, actualFrameExpQuat]
    change (quat (actualFrameCosSeries s) _ _ _ 0 0).re = Real.cos r
    simp [quat,Complex.mul_re]
    rw [←hr,actualFrameCosSquareEval]
  have hnorm : actualClipNormSq (actualFrameExpGroup v) = Real.sin r^2 := by
    rw [actualClipNormSq_value,hre]
    nlinarith [Real.sin_sq_add_cos_sq r]
  have hvec : (![actualClipVector (actualFrameExpGroup v) 2,
                actualClipVector (actualFrameExpGroup v) 1,
                actualClipVector (actualFrameExpGroup v) 0] : Fin 3 → ℝ) =
      fun c => actualFrameSincSeries s * v c := by
    rw [actualClipVector_frame]
    funext c
    fin_cases c <;> rfl
  unfold actualProtectedRelativeLog3
  rw [hnorm,hvec]
  funext c
  change actualClipAsinFactor (Real.sin r^2) * (actualFrameSincSeries s * v c) = v c
  by_cases hz : r=0
  · have hsz : s=0 := by simpa [hz] using hr.symm
    have hsum : v 0^2+v 1^2+v 2^2=0 := by
      simpa [s,Fin.sum_univ_three] using hsz
    have h0 : v 0=0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
    have h1 : v 1=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]
    have h2 : v 2=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    fin_cases c <;> simp [h0,h1,h2]
  · rw [←hr,actualFrameSincSquareEval _ hz]
    have hscalar := actualClipAsinFactor_sin_mul r hr0 hcap'
    rw [←mul_assoc,←mul_div_assoc,hscalar,div_self hz,one_mul]

/-- Reenter the actual non-frozen held-field reconstruction, on the literal
current fitted chart. No arbitrary source log or replacement link. -/
theorem actualHeldNativeField_log_at
    {I : Type} [Fintype I] [DecidableEq I] {R : Type} [Fintype R]
    {n : ℕ} [NeZero n]
    (w : Windows I (Link n × Fin 3)) (A : Rows (Link n × Fin 3) R)
    (g : ℝ) (Ubar UF : Config n) (frozen : Link n → Bool) (z : I → ℝ) (i : I)
    (hfree : frozen (w.loc i).1 = false)
    (hcap : Real.sqrt (∑c, (actualHeldCoordinate w A g z ((w.loc i).1,c))^2)
        < Real.pi/2) :
    actualProtectedRelativeLog3
      (actualHeldNativeField w A g Ubar UF frozen z (w.loc i).1 * (Ubar (w.loc i).1)⁻¹)
      (w.loc i).2 = w.mean A i + g*z i := by
  rw [actualHeldNativeField]
  simp only [hfree, Bool.false_eq_true, if_false, mul_assoc, mul_inv_cancel, mul_one]
  rw [actualProtectedRelativeLog3_exp _ hcap]
  exact actualHeldCoordinate_at w A g z i

end Step17Source.Occupied.HardTwo
