import D4Bridge.TimeTest

/-! All time commutators of a sampled field are sampled on the same
rectangles. Derivatives preserve the original localization region. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    (he : ∀ i, 0 < e i)
    {C : ℝ} {p : ℕ} (hD : Raw S e D C p)

include he hD in
theorem tested_moment (f : SpaceTest) (l m i : ℕ) :
    S.read (auxSymbol (actualPlateauMoment l) (e i)) * sample S e D f l m i -
      sample S e D f l m i * S.read (auxSymbol (actualPlateauMoment m) (e i)) =
        sample S e D (timeTest f) l m i := by
  have hl := sample_left S e D he hD f (le_refl l) m i
  have hr := sample_right S e D he hD f l (le_refl m) i
  nth_rw 1 [← hl]
  nth_rw 2 [← hr]
  rw [← mul_assoc,plateau_left S (he i),mul_assoc _ (S.cut (e i*m)),plateau_right S (he i),
    smul_mul_assoc,mul_smul_comm,← smul_sub]
  exact sample_time S e D he f l m i

def timeChain (f : SpaceTest) : ℕ → SpaceTest
  | 0 => f
  | r+1 => timeTest (timeChain f r)

theorem timeChain_local {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) (r : ℕ) :
    LocalTest η (timeChain f r) := by
  induction r with
  | zero => exact hf
  | succ _ ih => exact timeTest_local ih

#print axioms XuGap.NativeSchwartz.tested_moment
#print axioms XuGap.NativeSchwartz.timeChain
#print axioms XuGap.NativeSchwartz.timeChain_local
end XuGap.NativeSchwartz
