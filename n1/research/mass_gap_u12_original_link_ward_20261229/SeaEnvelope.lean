import XuGap.SeaSample
import XuGap.SeaSizes
import Mathlib.Data.List.Sublists

/-!
# An integrable envelope built from the actual intact subwords

At each fixed degree use the sum over distinct sublists. The strong
average estimate only needs the first moments of the intact physical
words. The inverse mass is used for fixed-regulator integrability
and for multiplying an error, never for the main high term.
-/

noncomputable section
open scoped Matrix BigOperators Classical
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (p : Sizes)

structure Experiment.Prepared : Prop where
  regular : S.Regular
  bounds : ∀ᵐ z ∂S.μ, S.Fits p z

def subwords (l : List I) := l.sublists.toFinset

theorem subwords_mem (k l : List I) : k ∈ subwords l ↔ List.Sublist k l := by
  rw [subwords,List.mem_toFinset,List.mem_sublists]

def Experiment.intact (l : List I) (z : Ω) :=
  ∑ k ∈ subwords l, ‖(S.draw z).full k‖

theorem Experiment.subword_le {k l : List I} (hk : List.Sublist k l) (z : Ω) :
    ‖(S.draw z).full k‖ ≤ S.intact l z :=
  Finset.single_le_sum (f := fun k => ‖(S.draw z).full k‖)
    (fun _ _ => norm_nonneg _) ((subwords_mem k l).mpr hk)

theorem Experiment.Fits.envelope {S : Experiment n I Ω} {p : Sizes} {z : Ω}
    (F : S.Fits p z) (hz : gaugeDensity S.β (S.D.link z) ≠ 0) (l : List I) :
    (S.draw z).envelope l (price (S.crude p) l.length) (S.intact l z) :=
  fun k hk => ⟨F.word hz l.length k hk.length_le,S.subword_le hk z⟩

variable {S p} (h : S.Prepared p)
include h

theorem Experiment.Prepared.full_int (l : List I) :
    Integrable (fun z => (S.draw z).full l) S.μ := by
  letI := S.prob
  apply (integrable_const (price (S.crude p) l.length)).mono'
    (h.regular.full_meas l).aestronglyMeasurable
  filter_upwards [S.support,h.bounds] with z hz F
  exact F.word hz _ l le_rfl

theorem Experiment.Prepared.intact_int (l : List I) :
    Integrable (S.intact l) S.μ :=
  integrable_finset_sum (subwords l) fun k _ => (h.full_int k).norm

theorem Experiment.Prepared.intact_total (l : List I) :
    (∫ z, S.intact l z ∂S.μ) =
      ∑ k ∈ subwords l, ∫ z, ‖(S.draw z).full k‖ ∂S.μ := by
  exact integral_finset_sum (subwords l) fun k _ => (h.full_int k).norm

theorem Experiment.Prepared.intact_le (l : List I) {B : ℝ}
    (hb : ∀ k, List.Sublist k l → (∫ z, ‖(S.draw z).full k‖ ∂S.μ) ≤ B) :
    (∫ z, S.intact l z ∂S.μ) ≤ (subwords l).card * B := by
  rw [h.intact_total]
  apply (Finset.sum_le_sum fun k hk => hb k ((subwords_mem k l).mp hk)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]

#print axioms XuGap.Measured.Sea.Experiment.Prepared
#print axioms XuGap.Measured.Sea.subwords
#print axioms XuGap.Measured.Sea.subwords_mem
#print axioms XuGap.Measured.Sea.Experiment.intact
#print axioms XuGap.Measured.Sea.Experiment.subword_le
#print axioms XuGap.Measured.Sea.Experiment.Fits.envelope
#print axioms XuGap.Measured.Sea.Experiment.Prepared.full_int
#print axioms XuGap.Measured.Sea.Experiment.Prepared.intact_int
#print axioms XuGap.Measured.Sea.Experiment.Prepared.intact_total
#print axioms XuGap.Measured.Sea.Experiment.Prepared.intact_le

end XuGap.Measured.Sea
