import XuGap.WardDeflatedRecover

/-!
# Transfer every pressure coefficient without an ordered eigenvalue theorem
-/

noncomputable section
open XuGap.ActualU1PolaritySpectralU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable [Nonempty I]

theorem series_spec (v : I → ℝ) (t : ℝ) :
    series (levels (spec (frame A) v)) t = series (fun i => v i^2) t := by
  apply Complex.ofReal_injective
  rw [series,← shifted_det,shifted,self_spec,spec_mul _ (frame_unit A),
    ← spec_smul]
  have hv : v*v = fun i => v i^2 := by funext; simp [pow_two]
  have he : 1 + spec (frame A) (t • (v*v)) =
      spec (frame A) (line (fun i => v i^2) t) := by
    rw [line,spec_add,spec_one _ (frame_onto A),hv]
  rw [he,det_spec]
  rfl

theorem through_spectral (v : I → ℝ) (q : ℕ) :
    totalThrough (levels (spec (frame A) v)) q = totalThrough (fun i => v i^2) q := by
  rw [← scaled_recover,← scaled_recover (fun i => v i^2)]
  simp_rw [series_spec]

theorem through_inverse (ha : ∀ i, 0 < levels A i) (b : ℝ) (q : ℕ) :
    totalThrough (levels (resolvent A b)) q = totalThrough (slots A b) q := by
  rw [as_spectral _ _ ha,through_spectral]
  rfl

#print axioms XuGap.WardDeflated.series_spec
#print axioms XuGap.WardDeflated.through_spectral
#print axioms XuGap.WardDeflated.through_inverse

end XuGap.WardDeflated
