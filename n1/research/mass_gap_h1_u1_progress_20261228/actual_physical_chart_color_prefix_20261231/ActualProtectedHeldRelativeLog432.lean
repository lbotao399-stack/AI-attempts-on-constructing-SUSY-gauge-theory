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
  have hp : 0 < Real.pi := Real.pi_pos
  have hrlo : -(Real.pi / 2) < r := by linarith
  have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨hrlo,hcap⟩
  have hs0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr (by linarith)
  have hs1 : Real.sin r < 1 := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh) (show 0≤Real.sin r+1 by linarith)
    nlinarith [Real.sin_sq_add_cos_sq r, sq_pos_of_pos hc]
  let f : ℝ → ℝ := fun t => Real.arcsin (Real.sin r * t)
  let k : ℝ → ℝ := fun t => Real.sin r * (Real.sqrt (1 - Real.sin r ^ 2 * t ^ 2))⁻¹
  have hst (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      0 ≤ Real.sin r*t ∧ Real.sin r*t < 1 := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact ⟨mul_nonneg hs0 ht.1, (mul_le_of_le_one_right hs0 ht.2).trans_lt hs1⟩
  have hpos (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      0 < 1 - Real.sin r^2*t^2 := by
    have hx := hst t ht
    nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + Real.sin r*t by linarith [hx.1])]
  have hk0 : Continuous (fun t : ℝ => Real.sqrt (1 - Real.sin r^2*t^2)) := by fun_prop
  have hk1 : ContinuousOn (fun t : ℝ => (Real.sqrt (1 - Real.sin r^2*t^2))⁻¹)
      (uIcc (0:ℝ) 1) := by
    exact hk0.continuousOn.inv₀ (fun t ht => (Real.sqrt_pos.2 (hpos t ht)).ne')
  have hk : ContinuousOn k (uIcc (0:ℝ) 1) := by
    exact continuousOn_const.mul hk1
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt f (k t) t := by
    have hx := hst t ht
    have hleft : Real.sin r*t ≠ -1 := by linarith [hx.1]
    have hright : Real.sin r*t ≠ 1 := ne_of_lt hx.2
    have hlin : HasDerivAt (fun q : ℝ => Real.sin r*q) (Real.sin r) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sin r)
    have h := (Real.hasDerivAt_arcsin hleft hright).comp t hlin
    convert h using 1 <;> simp only [f,k,Function.comp_apply,one_div,mul_pow] <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hk.intervalIntegrable
  have hfi : f 1 - f 0 = r := by
    simp [f, Real.arcsin_sin (le_of_lt hrlo) (le_of_lt hcap)]
  rw [hfi] at hFTC
  change (∫t in (0:ℝ)..1, Real.sin r *
    (Real.sqrt (1 - Real.sin r ^ 2*t^2))⁻¹) = r at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  exact (mul_comm _ _).trans hFTC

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
    {I : Type*} [Fintype I] [DecidableEq I] {R : Type*} [Fintype R]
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
