import XuGap.PolynomialOrbit
import XuGap.FiniteLow

/-!
# Continuous dependence of a fixed low transfer matrix on finitely many corners
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (e : GapScale)
  {D F : ℝ → H →L[ℂ] H}
  {I : Type} {l : Filter I} {Y Z : I → ℝ → H →L[ℂ] H}

def lowMatrix (D : ℝ → H →L[ℂ] H) (f : TimeTest) (j k : ℕ) :=
  ∫ t, f t • polynomialTable S e D j k t

theorem lowMatrix_integrable (f : TimeTest) (j k : ℕ) :
    Integrable (fun t => f t • polynomialTable S e D j k t) := by
  apply smear_integrable volume f _ (fun t => block_norm _ (D (1+↑(j+k:ℕ))) _
    (S.slice_contract e j t 0) (S.slice_contract e k (-t) 0))
  have he : polynomialTable S e D j k =
      clockMotion S (scaledClock e j) (scaledClock e k) (polynomialTable S e D j k 0) := by
    funext t
    simp only [polynomialTable,clockMotion,neg_zero]
    rw [S.slice_clock e j t 0,S.slice_clock_right e k (-t) 0]
    simp only [mul_assoc]
  change Continuous (polynomialTable S e D j k)
  rw [he]
  exact clockMotion_cont _ _ _ _

theorem lowMatrix_sub (D F : ℝ → H →L[ℂ] H) (f : TimeTest) (j k : ℕ) :
    ‖lowMatrix S e D f j k - lowMatrix S e F f j k‖ ≤
      (∫ t, ‖f t‖) * ‖D (1+↑(j+k:ℕ)) - F (1+↑(j+k:ℕ))‖ := by
  rw [lowMatrix,lowMatrix,← integral_sub (lowMatrix_integrable S e f j k)
    (lowMatrix_integrable S e f j k)]
  simp_rw [← smul_sub,polynomialTable,← sub_mul,← mul_sub]
  exact convolution_L1 volume f f.integrable (fun t =>
    block_norm _ _ _ (S.slice_contract e j t 0) (S.slice_contract e k (-t) 0))

def MatrixLimit (Y : I → ℝ → H →L[ℂ] H) (D : ℝ → H →L[ℂ] H) (l : Filter I) : Prop :=
  ∀ j : ℕ, Tendsto (fun n => Y n (1+(j:ℝ))) l (𝓝 (D (1+(j:ℝ))))

theorem MatrixLimit.low (h : MatrixLimit Y D l) (f : TimeTest) (j k : ℕ) :
    Tendsto (fun n => lowMatrix S e (Y n) f j k) l (𝓝 (lowMatrix S e D f j k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => lowMatrix_sub S e _ _ f j k) ?_
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp (h (j+k))).const_mul
    (∫ t, ‖f t‖)

#print axioms XuGap.lowMatrix_integrable
#print axioms XuGap.lowMatrix_sub
#print axioms XuGap.MatrixLimit.low

end XuGap
