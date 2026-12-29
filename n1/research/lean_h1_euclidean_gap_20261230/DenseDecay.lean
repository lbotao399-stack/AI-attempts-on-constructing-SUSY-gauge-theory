import BandRead

/-!
# A common exponent on a dense test family suffices

Only the diagonal readings at positive even times enter. Their prefactors
and their unbounded sets of good times may depend on the vector.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

/-- A single common rate with no uniform constant or common sequence of times. -/
def JointSpectrum.denseRead (D : Set H) (e : ℝ) : Prop :=
  ∀ v ∈ D, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    ‖⟪v,(S.buffer ^ ((n+1)+(n+1))) v⟫_ℂ - ⟪v,S.cut 0 v⟫_ℂ‖ ≤
      C * Real.exp (-e) ^ ((n+1)+(n+1))

theorem JointSpectrum.equal_on_readings {D : Set H}
    {e d : ℝ} (hd : 0 ≤ d) (hde : d < e) (h : S.denseRead D e) :
    Set.EqOn (S.cut d) (S.cut 0) D := by
  intro v hv
  obtain ⟨C, hC⟩ := h v hv
  have hpow : Tendsto (fun n : ℕ => Real.exp (d + -e) ^ ((n+1)+(n+1)))
      atTop (𝓝 0) := by
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith : d + -e < 0))).comp
      (show Tendsto (fun n : ℕ => (n+1)+(n+1)) atTop atTop from
        tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id)
  have lim : Tendsto (fun n : ℕ => C * Real.exp (d + -e) ^ ((n+1)+(n+1)))
      atTop (𝓝 0) := by simpa only [mul_zero] using hpow.const_mul C
  apply Classical.byContradiction
  intro bad
  have nz : (S.cut d - S.cut 0) v ≠ 0 := sub_ne_zero.mpr bad
  have pos := pow_pos (norm_pos_iff.mpr nz) 2
  obtain ⟨n,hn,lt⟩ := (hC.and_eventually (lim.eventually (gt_mem_nhds pos))).exists
  apply (not_le_of_gt lt)
  refine (S.band_read hd n v).trans ?_
  rw [Real.exp_add, mul_pow, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (Real.exp_pos _).le _)

theorem JointSpectrum.flat_of_denseRead {D : Set H} (hdense : Dense D)
    {e d : ℝ} (hd : 0 ≤ d) (hde : d < e) (h : S.denseRead D e) :
    S.cut d = S.cut 0 := by
  have eq := S.equal_on_readings hd hde h
  ext v
  exact eq.closure (S.cut d).continuous (S.cut 0).continuous (hdense v)

theorem JointSpectrum.denseRead_of_flat {e : ℝ} (h : S.cut e = S.cut 0) (D : Set H) :
    S.denseRead D e := by
  intro v _
  refine ⟨‖v‖ * ‖v‖, (Eventually.of_forall fun n => ?_).frequently⟩
  rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_assoc, mul_comm ‖v‖ (Real.exp _ ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact ((S.buffer ^ ((n+1)+(n+1)) - S.cut 0).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (S.buffer_iterates h (n+1+n)) (norm_nonneg _))

/-- The rate passes to every strictly smaller closed cut. The vector
prefactors need not be bounded on the test family. -/
theorem JointSpectrum.gap_iff_denseRead {D : Set H} (hdense : Dense D) :
    (∃ e : ℝ, 0 < e ∧ S.cut e = S.cut 0) ↔ (∃ e : ℝ, 0 < e ∧ S.denseRead D e) := by
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,S.denseRead_of_flat h D⟩
  · rintro ⟨e,he,h⟩
    obtain ⟨d,hd,hde⟩ := exists_between he
    exact ⟨d,hd,S.flat_of_denseRead hdense hd.le hde h⟩

#print axioms XuGap.JointSpectrum.denseRead
#print axioms XuGap.JointSpectrum.equal_on_readings
#print axioms XuGap.JointSpectrum.flat_of_denseRead
#print axioms XuGap.JointSpectrum.denseRead_of_flat
#print axioms XuGap.JointSpectrum.gap_iff_denseRead
end XuGap
