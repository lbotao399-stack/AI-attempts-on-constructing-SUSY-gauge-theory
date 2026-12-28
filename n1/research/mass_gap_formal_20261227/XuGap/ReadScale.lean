import XuGap.BandRead
import XuGap.UniformSlice
import XuGap.KernelDivision

/-!
# The shell multiplier under a change of energy and space units
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


open scoped SchwartzMap

def scaleOf (c : ℝ) : GapScale :=
  if h : c ∈ GapScale then ⟨c,h⟩ else physicalUnit

theorem scaleOf_val {c : ℝ} (hc : 0 < c) (hu : c ≤ 1) : (scaleOf c : ℝ) = c := by
  simp only [scaleOf,dif_pos (show c ∈ GapScale from ⟨hc,hu⟩)]

theorem shellShift_units (s b r : ℝ) (x : Momentum) :
    r⁻¹ • shellShift (s*b) x = shellShift (s*(b*r)) x := by
  rw [shellShift_apply,shellShift_apply,smul_smul]
  simp only [mul_inv_rev]
  congr 1
  ring

theorem ContinuumSector.slice_band_read (f : 𝓢(Momentum,ℂ)) (e : GapScale)
    (D : ℝ → H →L[ℂ] H) {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    shellRead f (s*b) (sliceTranslate S e D b) = X.shell.bandRead f (b*e) s (D b) := by
  rw [ShellTranslations.bandRead_apply,shellRead,shellRead]
  have he : 0 ≤ b*e := mul_nonneg hb e.property.1.le
  apply integral_congr_ae
  filter_upwards with x
  change _ • S.moving _ _ _ _ = _ • S.finiteShift _ _ _
  rw [JointSpectrum.moving,S.finiteShift_apply,max_eq_left he,shellShift_units]

theorem ContinuumSector.slice_terminal (f : 𝓢(Momentum,ℂ)) (e : GapScale)
    (D : ℝ → H →L[ℂ] H) (s : ℝ) :
    shellRead f s (sliceTranslate S e D 1) = X.shell.bandRead f e s (D 1) := by
  simpa only [one_mul,mul_one] using X.slice_band_read f e D zero_le_one s

#print axioms XuGap.scaleOf_val
#print axioms XuGap.shellShift_units
#print axioms XuGap.ContinuumSector.slice_band_read
#print axioms XuGap.ContinuumSector.slice_terminal

end XuGap
