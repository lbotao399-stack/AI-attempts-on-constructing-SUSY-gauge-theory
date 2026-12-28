import XuGap.ClockLimit
import XuGap.ScaledSpatial

/-!
# Interval motion on both sides of a compressed point
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

variable {j k : ℕ} (a : SliceClock j) (b : SliceClock k)

def clockMotion (X : H →L[ℂ] H) (t : ℝ) :=
  a.group S t * X * b.group S (-t)

theorem clockMotion_add (X : H →L[ℂ] H) (t u : ℝ) :
    clockMotion S a b X (t+u) = clockMotion S a b (clockMotion S a b X t) u := by
  unfold clockMotion
  rw [add_comm t u,a.add,neg_add_rev,b.add]
  simp only [mul_assoc]

theorem clockMotion_cont (X : H →L[ℂ] H) :
    Continuous (clockMotion S a b X) :=
  ((a.cont S).mul continuous_const).mul ((b.cont S).comp continuous_neg)

theorem clockMotion_derivative [CompleteSpace H] (X : H →L[ℂ] H) (t : ℝ) :
    HasLineDerivAt ℝ (clockMotion S a b X)
      (timeAction 1 (a.generator S) (b.generator S) (clockMotion S a b X t)) t 1 := by
  let Y := clockMotion S a b X t
  have hn : HasDerivAt (fun s => b.group S (-s)) (-(Complex.I • b.generator S)) 0 := by
    have e : HasDerivAt (b.group S) (Complex.I • b.generator S) (-(0:ℝ)) :=
      by rw [neg_zero]; exact b.derivative S
    simpa using e.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  have d := ((a.derivative S).mul_const Y).mul hn
  simp only [a.origin,neg_zero,b.origin,one_mul,mul_one,smul_mul_assoc,
    mul_neg,mul_smul_comm] at d
  rw [HasLineDerivAt]
  simp only [smul_eq_mul,mul_one,clockMotion_add S a b X t]
  change HasDerivAt _ ((Complex.I * ↑(1:ℝ)) •
    (a.generator S * Y - Y * b.generator S)) 0
  rw [Complex.ofReal_one,mul_one,smul_sub,sub_eq_add_neg]
  exact d

theorem JointSpectrum.slice_clock (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    S.sliceWave e j t x = (scaledClock e j).group S t * S.sliceWave e j 0 x := by
  unfold JointSpectrum.sliceWave SliceClock.group
  rw [← S.mul ((scaledClock e j).phase_bounded _) (scaledSymbol_bounded _ _ _ _)]
  apply S.congr (scaledSymbol_bounded _ _ _ _) (((scaledClock e j).phase_bounded _).product
    (scaledSymbol_bounded _ _ _ _))
  intro p hp
  let q := rescaledMomentum e p
  have hq := rescaled_future e p hp
  change translationWave (t,x) q * sliceSymbol j q =
    timePhase ((scaledClock e j).value p) t * (translationWave (0,x) q * sliceSymbol j q)
  unfold sliceSymbol
  split
  next h =>
    have hl : (j:ℝ) ≤ q.1 := by
      rcases h.1 with hz|hv
      · rw [hz,Nat.cast_zero]
        exact (norm_nonneg _).trans hq
      exact hv.le
    have he : (scaledClock e j).value p = q.1 :=
      (congrArg (min ((j:ℝ)+1)) (max_eq_right hl)).trans (min_eq_right h.2)
    rw [he,mul_one,mul_one]
    have hu := translationWave_add (t,0) (0,x) q
    simpa [translationWave,timePhase] using hu
  simp

theorem JointSpectrum.borel_commute {f g : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (hg : BoundedSymbol g) : Commute (S.read f) (S.read g) := by
  show S.read f * S.read g = S.read g * S.read f
  rw [← S.mul hf hg,← S.mul hg hf]
  exact congrArg S.read (funext fun _ => mul_comm _ _)

theorem JointSpectrum.slice_clock_right (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    S.sliceWave e j t x = S.sliceWave e j 0 x * (scaledClock e j).group S t := by
  rw [S.slice_clock e j t x]
  exact (S.borel_commute ((scaledClock e j).phase_bounded _) (scaledSymbol_bounded _ _ _ _)).eq

theorem spatialBlock_motion (D : ℝ → H →L[ℂ] H) (e : GapScale)
    (j k : ℕ) (t : ℝ) (x : Spatial) :
    spatialBlock S D e j k t x =
      clockMotion S (scaledClock e j) (scaledClock e k) (spatialBlock S D e j k 0 x) t := by
  simp only [clockMotion,spatialBlock,neg_zero]
  rw [S.slice_clock e j t x,S.slice_clock_right e k (-t) (-x)]
  simp only [mul_assoc]

#print axioms XuGap.clockMotion_add
#print axioms XuGap.clockMotion_cont
#print axioms XuGap.clockMotion_derivative
#print axioms XuGap.JointSpectrum.slice_clock
#print axioms XuGap.JointSpectrum.borel_commute
#print axioms XuGap.JointSpectrum.slice_clock_right
#print axioms XuGap.spatialBlock_motion

end XuGap
