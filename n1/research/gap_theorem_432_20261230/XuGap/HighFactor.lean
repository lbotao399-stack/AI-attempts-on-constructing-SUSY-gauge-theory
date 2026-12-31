import XuGap.BandDecay
import XuGap.TimeWord

/-!
# One high transfer suffices

Localize the entire product. Restore the full product in the new
order after moving the high factor. Both replacements have rapid
errors in smooth energy norms. There is no projection at the
exchange, even between two other fields in the same word.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

variable {ι : Type*} {m : ℕ} {C : ℝ} {b : ContDiffBump (0 : ℝ)}
    (S : ∀ w, SeparatedFields ι (E w) m C b) (hc : 0 ≤ C)

variable [CompleteSpace H]

include hc in
theorem SeparatedFields.rising (f g : TimeTest) (l r : List ι) (i : ι) (hi : i ∉ l) :
    BandDecay E (fun w => (S w).word f l * ((S w).field i).scaled timeRising *
      (S w).word g r) := by
  have left := SeparatedFields.word_window S hc f l
  have right := SeparatedFields.word_window S hc g r
  have high := TimeField.window (fun w => (S w).field i) hc b timeRising
  have killed : BandDecay E (fun w => ((S w).field i).scaled timeRising *
      (S w).word f l * (S w).word g r) := by
    apply band_decay_killed
    intro w n a K hk hn v
    exact TimeField.rising_left ((S w).spectral i) (zero_lt_one.trans_le hk) hn
      ((S w).word f l K ((S w).word g r K (a.includeBand v)))
  refine BandDecay.restore ?_ ((left.mul high).mul right)
  refine (killed.localize ((high.mul left).mul right)).compare ?_
  intro w n a K hk hn v
  change ‖(E w).read n ((((S w).localWord f l * ((S w).field i).localScale b timeRising *
      (S w).localWord g r) K) (a.includeBand v))‖ =
    ‖(E w).read n (((((S w).field i).localScale b timeRising * (S w).localWord f l *
      (S w).localWord g r) K) (a.includeBand v))‖
  rw [(S w).move_left timeRising f i l hi,smul_mul_assoc,Pi.smul_apply,
    LinearMap.smul_apply, map_smul,norm_smul,(S w).sign_norm,one_mul]

include hc in
theorem SeparatedFields.falling (f g : TimeTest) (l r : List ι) (i : ι) (hi : i ∉ r) :
    BandDecay E (fun w => (S w).word f l * ((S w).field i).scaled timeFalling *
      (S w).word g r) := by
  have left := SeparatedFields.word_window S hc f l
  have right := SeparatedFields.word_window S hc g r
  have high := TimeField.window (fun w => (S w).field i) hc b timeFalling
  have killed : BandDecay E (fun w => (S w).word f l * (S w).word g r *
      ((S w).field i).scaled timeFalling) := by
    apply band_decay_killed
    intro w n a K hk hn v
    change (E w).read n (((S w).word f l * (S w).word g r) K
      (((S w).field i).smear (timeDilate timeFalling K) (a.includeBand v))) = 0
    rw [TimeField.falling_right ((S w).spectral i) (zero_lt_one.trans_le hk) hn a v,
      map_zero, map_zero]
  refine BandDecay.restore ?_ ((left.mul high).mul right)
  refine (killed.localize ((left.mul right).mul high)).compare ?_
  intro w n a K hk hn v
  change ‖(E w).read n ((((S w).localWord f l * ((S w).field i).localScale b timeFalling *
      (S w).localWord g r) K) (a.includeBand v))‖ =
    ‖(E w).read n ((((S w).localWord f l * (S w).localWord g r *
      ((S w).field i).localScale b timeFalling) K) (a.includeBand v))‖
  rw [mul_assoc,(S w).move_right timeFalling g i r hi,mul_smul_comm,← mul_assoc,Pi.smul_apply,
    LinearMap.smul_apply, map_smul,norm_smul,(S w).sign_norm,one_mul]

end XuGap
