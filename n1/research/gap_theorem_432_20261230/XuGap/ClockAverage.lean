import XuGap.ClockMotion
import XuGap.SliceSpectrum

/-!
# The spatial convolution and its time orbit
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.slice_select (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    (S.rescale e).resolution.band j * S.sliceWave e j t x = S.sliceWave e j t x := by
  change S.read (fun p => sliceSymbol j (rescaledMomentum e p)) * S.read (scaledSymbol e j t x) = _
  rw [← S.mul ((slice_bounded j).rescale e) (scaledSymbol_bounded _ _ _ _)]
  apply congrArg S.read
  funext p
  unfold scaledSymbol sliceSymbol
  split <;> simp

variable [CompleteSpace H] (D : ℝ → H →L[ℂ] H) (b : ContDiffBump (0:Spatial))
  (e : GapScale) (j k : ℕ)

end XuGap
