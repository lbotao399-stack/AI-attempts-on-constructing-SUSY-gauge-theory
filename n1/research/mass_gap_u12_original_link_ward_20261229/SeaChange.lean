import XuGap.SeaEnvelope
import XuGap.SeaDisplay
import XuGap.SeaEnergy

/-!
# One average for each changed row

First integrate the jump in the same physical law. The key term is
the paid moment of the *difference*, with a retained power of m.
A deterministic contact of size A + R is added to each changed end.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (p : Sizes)

def Experiment.moved (i : I) (z : Ω) :=
  len (S.diff i z ᵥ* green (S.D.link z) S.m)

def Experiment.payment (i : I) (z : Ω) := S.m * (S.moved i z)^2

def Experiment.average (i : I) := ∫ z, S.payment i z ∂S.μ

theorem Experiment.paid (i : I) (l : Ω → Line n)
    (hl : ∀ z, S.diff i z = (l z).row) (z : Ω) :
    S.payment i z = compulsory (S.D.link z) (l z) S.m := by
  rw [payment,moved,hl]
  rfl

theorem Experiment.average_nonneg (i : I) : 0 ≤ S.average i :=
  integral_nonneg fun _ => mul_nonneg S.pos.le (sq_nonneg _)

variable {S p} (h : S.Prepared p)

theorem Experiment.Regular.diff_meas (h : S.Regular) (i : I) :
    Measurable (S.diff i) :=
  (h.shifted i).sub (h.comparison i)

theorem Experiment.Regular.moved_meas (h : S.Regular) (i : I) :
    AEStronglyMeasurable (S.moved i) S.μ := by
  apply AEMeasurable.aestronglyMeasurable
  apply S.D.extend S.β S.even S.m
  exact len_cont.measurable.comp (row_meas ((h.diff_meas i).comp measurable_subtype_coe)
    (S.D.green_meas S.β S.pos))

include h

theorem Experiment.Prepared.payment_int (i : I) : Integrable (S.payment i) S.μ := by
  letI := S.prob
  apply (integrable_const (S.m*((p.A+p.R)/S.m)^2)).mono'
    (((h.regular.moved_meas i).pow 2).const_mul S.m)
  filter_upwards [S.support,h.bounds] with z hz F
  change ‖S.m*(S.moved i z)^2‖ ≤ S.m*((p.A+p.R)/S.m)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg S.pos.le (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ S.pos.le
  apply pow_le_pow_left₀ (len_nonneg _)
  exact (evolved_le _ hz (seaHeights _ hz) S.pos (S.diff i z) S.small).trans
    (div_le_div_of_nonneg_right (F.difference i) S.pos.le)

theorem Experiment.Prepared.moved_mean (i : I) :
    Integrable (S.moved i) S.μ ∧ (∫ z, S.moved i z ∂S.μ) ≤ √(S.average i / S.m) := by
  letI := S.prob
  exact weighted_mean _ S.pos (h.regular.moved_meas i) (h.payment_int i)

theorem Experiment.Prepared.touch_mean (i : I) :
    Integrable (fun z => len (S.diff i z)) S.μ ∧
    (∫ z, len (S.diff i z) ∂S.μ) ≤ p.A + p.R := by
  letI := S.prob
  have hc : Integrable (fun _ : Ω => p.A+p.R) S.μ := integrable_const _
  have ht : Integrable (fun z => len (S.diff i z)) S.μ := by
    apply hc.mono' (len_cont.measurable.comp (h.regular.diff_meas i)).aestronglyMeasurable
    filter_upwards [h.bounds] with z F
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (len_nonneg _)]
    exact F.difference i
  refine ⟨ht,?_⟩
  have t := integral_mono_ae ht hc (h.bounds.mono fun _ F => F.difference i)
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using t

theorem Experiment.Prepared.change_int (i : I) : Integrable (S.change i) S.μ :=
  (h.moved_mean i).1.add (h.touch_mean i).1

theorem Experiment.Prepared.change_mean (i : I) :
    (∫ z, S.change i z ∂S.μ) ≤ √(S.average i / S.m) + (p.A+p.R) := by
  change (∫ z, S.moved i z + len (S.diff i z) ∂S.μ) ≤ _
  rw [integral_add (h.moved_mean i).1 (h.touch_mean i).1]
  exact add_le_add (h.moved_mean i).2 (h.touch_mean i).2

#print axioms XuGap.Measured.Sea.Experiment.moved
#print axioms XuGap.Measured.Sea.Experiment.payment
#print axioms XuGap.Measured.Sea.Experiment.average
#print axioms XuGap.Measured.Sea.Experiment.paid
#print axioms XuGap.Measured.Sea.Experiment.average_nonneg
#print axioms XuGap.Measured.Sea.Experiment.Regular.diff_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.moved_meas
#print axioms XuGap.Measured.Sea.Experiment.Prepared.payment_int
#print axioms XuGap.Measured.Sea.Experiment.Prepared.moved_mean
#print axioms XuGap.Measured.Sea.Experiment.Prepared.touch_mean
#print axioms XuGap.Measured.Sea.Experiment.Prepared.change_int
#print axioms XuGap.Measured.Sea.Experiment.Prepared.change_mean

end XuGap.Measured.Sea
