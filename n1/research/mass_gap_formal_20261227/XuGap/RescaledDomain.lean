import XuGap.SliceSpectrum
import XuGap.ResolutionCompare

/-!
# Common domain for the unit and E-spaced spectral projections
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem slice_overlap (e : GapScale) (j k : ℕ) (p : FourMomentum)
    (hs : sliceSymbol j (rescaledMomentum e p) * sliceSymbol k p ≠ 0) :
    1+(j:ℝ) ≤ (1+(e:ℝ)⁻¹) * (1+k) ∧ 1+(k:ℝ) ≤ (1+(e:ℝ)) * (1+j) := by
  have he := e.property.1
  unfold sliceSymbol at hs
  split at hs
  next h =>
    split at hs
    next g =>
      change (j = 0 ∨ (j:ℝ) < p.1 / (e:ℝ)) ∧ p.1 / (e:ℝ) ≤ (j:ℝ)+1 at h
      have hj : (j:ℝ) ≤ (e:ℝ)⁻¹ * (1+k) := by
        rcases h.1 with h0|hl
        · rw [h0,Nat.cast_zero]
          positivity
        rw [← div_eq_inv_mul]
        exact hl.le.trans (div_le_div_of_nonneg_right (by linarith [g.2]) he.le)
      have hk : (k:ℝ) ≤ (e:ℝ)*(1+j) := by
        rcases g.1 with h0|hl
        · rw [h0,Nat.cast_zero]
          positivity
        exact hl.le.trans (by linarith [(div_le_iff₀ he).mp h.2])
      constructor <;> linarith
    simp at hs
  simp at hs

theorem JointSpectrum.overlap (e : GapScale) (j k : ℕ)
    (hs : (S.rescale e).resolution.band j * S.resolution.band k ≠ 0) :
    1+(j:ℝ) ≤ (1+(e:ℝ)⁻¹) * (1+k) ∧ 1+(k:ℝ) ≤ (1+(e:ℝ)) * (1+j) := by
  by_contra hn
  apply hs
  change S.read (fun p => sliceSymbol j (rescaledMomentum e p)) * S.read (sliceSymbol k) = 0
  rw [← S.mul ((slice_bounded j).rescale e) (slice_bounded k),← S.zero]
  exact congrArg S.read (funext fun p => Classical.byContradiction (fun h => hn (slice_overlap e j k p h)))

theorem JointSpectrum.same_domain (e : GapScale) :
    (S.rescale e).resolution.smooth = S.resolution.smooth := by
  have he := e.property.1
  apply le_antisymm
  · apply UnitResolution.compare (C := 1+(e:ℝ)) (by positivity)
    intro k j
    change _ ∨ S.read (sliceSymbol k) * S.read (fun p => sliceSymbol j (rescaledMomentum e p)) = 0
    rw [← (S.borel_commute ((slice_bounded j).rescale e) (slice_bounded k)).eq]
    exact or_iff_not_imp_right.mpr fun h => (S.overlap e j k h).2
  · apply UnitResolution.compare (C := 1+(e:ℝ)⁻¹) (by positivity)
    exact fun j k => or_iff_not_imp_right.mpr fun h => (S.overlap e j k h).1

def JointSpectrum.rescaledPieces (e : GapScale) : EnergyPieces S.resolution.smooth H where
  piece j := ((S.rescale e).resolution.band j).toLinearMap.comp S.resolution.smooth.subtype
  sep := by
    intro u hu
    have hz : ∀ j, (S.rescale e).resolution.band j u = 0 := hu
    apply Subtype.ext
    have he := (S.rescale e).resolution.exhaustive u
    simp only [hz,Finset.sum_const_zero] at he
    exact tendsto_nhds_unique he tendsto_const_nhds
  rapid p u := by
    have h : (u:H) ∈ (S.rescale e).resolution.smooth := by rw [S.same_domain]; exact u.property
    obtain ⟨C,hC⟩ := h p
    exact ⟨C,by rintro _ ⟨j,rfl⟩; exact hC j⟩

#print axioms XuGap.slice_overlap
#print axioms XuGap.JointSpectrum.overlap
#print axioms XuGap.JointSpectrum.same_domain

end XuGap
