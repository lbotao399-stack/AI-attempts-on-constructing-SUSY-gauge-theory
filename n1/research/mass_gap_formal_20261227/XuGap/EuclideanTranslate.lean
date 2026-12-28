import XuGap.EuclideanWord
import XuGap.AxisMotion
import XuGap.ClockMotion

/-!
# Reducing an arbitrary spacetime evaluation to an equal-time letter

Both arguments can be translated. The orthogonal complement of the
word space is also stable under real time, by self-adjoint damping.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H Λ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)

omit [CompleteSpace H] in
theorem JointSpectrum.translate_buffer (S : JointSpectrum H) (t : ℝ) (x : H) :
    S.translate (t • axis 0) (S.buffered x) = S.buffered (S.U (t,0) x) := by
  have he : splitPosition (t • axis 0) = (t,0) := by
    rw [axis_split]
    change (t * 1,t • (0:Spatial)) = (t,0)
    rw [mul_one,smul_zero]
  apply Subtype.ext
  change S.U (splitPosition (t • axis 0)) (S.buffer x) = S.buffer (S.U (t,0) x)
  rw [he]
  exact DFunLike.congr_fun (S.borel_commute (translationWave_bounded (t,0))
    bufferSymbol_bounded).eq x

theorem ContinuumSector.euclidean_annihilate (i : ι) (z : Momentum) {u v : H}
    (hu : u ∈ Z.euclideanHullᗮ) (hv : v ∈ Z.euclideanHull) :
    (Z.fields.form i).read z (J.buffered u) (J.buffered v) = 0 := by
  let t := -(z 0)
  have h : (z + t • axis 0) 0 = 0 := by
    change z 0 + -(z 0) * 1 = 0
    rw [mul_one,add_neg_cancel]
  rw [← Z.translate i z (t • axis 0),J.translate_buffer,J.translate_buffer,
    ← euclideanInsert_element]
  have a := Z.buffer_stable.buffer_orthogonal.stable_time
    Z.euclideanHull.isClosed_orthogonal t u hu
  have b := Z.buffer_stable.stable_time Z.euclidean_closed t v hv
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp a _
    (Z.letter_stable (some (i,⟨_,h⟩)) _ b))

#print axioms XuGap.JointSpectrum.translate_buffer
#print axioms XuGap.ContinuumSector.euclidean_annihilate

end XuGap
