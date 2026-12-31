import ChargeLimit.MeanProjection

/-! The bounded row and shear hypotheses are necessary for any
law of sectors with essentially bounded individual readings. Different
words may use different essential bounds and different null sets. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered Physical.Frames
variable {S : Type} [MeasurableSpace S] {P : Measure S}
  {M : S → Word → ℂ} {m : Word → ℂ}

def WordBounds (P : Measure S) (M : S → Word → ℂ) : Prop :=
  ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂P, ‖M s w‖ ≤ C

theorem WordBounds.sum (h : WordBounds P M) (v : Formal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂P, ‖readSum (M s) v‖ ≤ C := by
  induction v using atom_induction with
  | hz => exact ⟨0,le_rfl,Eventually.of_forall fun s => by simp⟩
  | ha a b ih ik =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := ik
    refine ⟨_,add_nonneg hC hD,?_⟩
    filter_upwards [hc,hd] with s hc' hd'
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add hc' hd')
  | hs z w =>
    obtain ⟨C,hC,hc⟩ := h w
    refine ⟨_,mul_nonneg (norm_nonneg z) hC,?_⟩
    filter_upwards [hc] with s hc'
    rw [map_smul,norm_smul,read_ket]
    exact mul_le_mul_of_nonneg_left hc' (norm_nonneg _)

lemma WordBounds.diagonal (h : WordBounds P M) (w : Word) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂P, square (M s) (ket w) ≤ C^2 := by
  obtain ⟨C,hC,hc⟩ := h.sum (gramWord (ket w) (ket w))
  refine ⟨_,Real.sqrt_nonneg C,?_⟩
  filter_upwards [hc] with s hc'
  rw [gramWord_read] at hc'
  rw [Real.sq_sqrt hC]
  exact (Complex.re_le_norm _).trans hc'

lemma Positive.back_bound (h : Positive (entry m)) (w : Word) (v : Formal) :
    ‖readSum m (back w v)‖^2 ≤ square m (ket w) * square m v := by
  obtain ⟨R⟩ := h.space
  have he : readSum m (back w v) = ⟪R.embed (ket w),R.embed v⟫_ℂ := by
    induction v using atom_induction with
    | hz => simp
    | ha _ _ ih ik => rw [map_add,map_add,map_add,inner_add_right,ih,ik]
    | hs z t =>
      rw [map_smul,map_smul,map_smul,inner_smul_right,R.pairing,gram_ket,back_entry,smul_eq_mul]
  have hn (u) : square m u = ‖R.embed u‖^2 :=
    (congrArg Complex.re (R.pairing u u).symm).trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)
  rw [he,hn,hn,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

namespace WordMean
variable [IsProbabilityMeasure P] (h : WordMean P M m) (hs : ∀ᵐ s ∂P, MomentAxioms (M s))
include h hs

theorem bounds (hb : WordBounds P M) : VacuumBounds m := by
  intro w
  obtain ⟨C,hC,hc⟩ := hb.diagonal w
  refine ⟨C,hC,fun v => ?_⟩
  have hv := h.form v v
  have he : (∫ s, square (M s) v ∂P) = square m v :=
    (integral_re hv.integrable).trans (congrArg Complex.re hv.mean)
  rw [h.fixed hs,← he,← integral_const_mul]
  refine integral_mono_ae (h.second_le (hs.mono fun _ g => g.core.state) _).1
    (hv.integrable.re.const_mul _) ?_
  filter_upwards [hs,hc] with s g ht
  exact (g.fields.positive.back_bound w v).trans (mul_le_mul_of_nonneg_right ht
    (g.fields.positive.nonnegative _))

theorem shear : ShearTest m := by
  intro w _
  rw [h.vanishes hs]
  filter_upwards [hs] with s g
  rw [map_sub,sub_eq_zero,read_gram,motion_ket,read_ket]
  exact g.invariant 0 (Pauli.shear 1) [] w

end WordMean
end ChargeLimit.GNS
