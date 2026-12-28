import XuGap.ChargeFamily

/-!
# Moving a compressed charge through a transfer matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable (a : BandFamily S Q) {b d : ℝ}

include a in
theorem BandFamily.band (e : GapScale) (hd : 0 < d) (j : ℕ) :
    Commute (Q d) ((S.rescale e).resolution.band j) := by
  cases j with
  | zero => rw [S.rescale_origin]; exact a.comm e.property.1 hd
  | succ j =>
    have h (n : ℕ) (hn : 0 < n) : Commute (Q d) ((S.rescale e).resolution.slice n) := by
      rw [← (S.rescale e).intervals _ hn,S.rescale_cut]
      exact a.comm (mul_pos e.property.1 (by exact_mod_cast hn)) hd
    have t := (h (j+1+1) (by omega)).sub_right (h (j+1) (by omega))
    simp only [UnitResolution.slice,Finset.sum_range_succ,add_sub_cancel_left] at t
    exact t

include a in
theorem BandFamily.wave (e : GapScale) (hd : 0 < d) (j : ℕ) (t : ℝ) :
    Commute (Q d) (S.sliceWave e j t 0) := by
  rw [S.slice_as_move]
  exact (a.motion hd _).mul_right (a.band e hd j)

theorem JointSpectrum.wave_fix (S : JointSpectrum H) (e : GapScale)
    (j : ℕ) (h : (1+(j:ℝ))*e ≤ b) (t : ℝ) :
    S.cut b * S.sliceWave e j t 0 = S.sliceWave e j t 0 ∧
      S.sliceWave e j t 0 * S.cut b = S.sliceWave e j t 0 := by
  have hl : S.cut b * (S.rescale e).resolution.band j =
      (S.rescale e).resolution.band j := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.mul_apply,← S.slice_bound e j x,
      ← ContinuousLinearMap.mul_apply,S.larger _ _ h]
  have hr : (S.rescale e).resolution.band j * S.cut b =
      (S.rescale e).resolution.band j := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.mul_apply,← (S.rescale e).band_self,
      ← (S.cut_band b).hermitian,← ContinuousLinearMap.mul_apply,hl,
      (S.rescale e).band_self]
  constructor
  · rw [S.slice_as_left,← mul_assoc,hl]
  · rw [S.slice_as_move,mul_assoc,hr]

include a in
theorem BandFamily.through (e : GapScale) (j : ℕ) (t : ℝ)
    (h : (1+(j:ℝ))*e ≤ b) (hd : b ≤ d) :
    Q d * S.sliceWave e j t 0 = S.sliceWave e j t 0 * Q b ∧
      S.sliceWave e j t 0 * Q d = Q b * S.sliceWave e j t 0 := by
  have hb := lt_of_lt_of_le (mul_pos (by positivity) e.property.1) h
  obtain ⟨hl,hr⟩ := S.wave_fix e j h t
  constructor
  · rw [← hl,← mul_assoc,a.right hb hd,hl,(a.wave e hb j t).eq]
  · rw [← hr,mul_assoc,a.left hb hd,hr,(a.wave e hb j t).symm.eq]

#print axioms XuGap.BandFamily.band
#print axioms XuGap.BandFamily.wave
#print axioms XuGap.JointSpectrum.wave_fix
#print axioms XuGap.BandFamily.through

end XuGap
