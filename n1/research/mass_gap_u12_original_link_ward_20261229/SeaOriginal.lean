import XuGap.SeaEnvelope
import XuGap.SeaDensity

/-!
# Returning the normalized reading to the undivided Ward observable

Both sides allow the same bounded history test. The right-order
orientation is still present. At no point is the conditional coefficient
attached to a second vacuum, including on a subword.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (l : List I) (v : Ω → ℂ)

def Experiment.original :=
  (∫ z, (gaugeDensity S.β (S.D.link z):ℂ) * (v z * S.raw z l) ∂S.D.base)
    / denominator (n := n) S.β S.m

theorem Experiment.order (z : Ω) (hz : gaugeDensity S.β (S.D.link z) ≠ 0) :
    v z * S.raw z l = vacuum (S.D.link z) S.m *
      (reversal ℂ l.length * (v z * (S.draw z).full l)) := by
  rw [S.raw_eq z hz]
  ac_rfl

theorem Experiment.exact :
    S.original l v = reversal ℂ l.length * (∫ z, v z * (S.draw z).full l ∂S.μ) := by
  rw [Experiment.original,← integral_const_mul]
  exact S.D.original S.β S.m S.even S.pos _ _ (S.order l v)

variable {S} {p : Sizes} (h : S.Prepared p)
include h

theorem Experiment.Prepared.integrable
    (hv : AEMeasurable v S.μ) (hu : ∀ᵐ z ∂S.μ, ‖v z‖ ≤ 1) :
    Integrable (fun z => (gaugeDensity S.β (S.D.link z):ℂ) * (v z * S.raw z l)) S.D.base := by
  apply (S.D.integrable_iff S.β S.m S.even S.pos _ _ (S.order l v)).mp
  have ht := (bounded_test _ _ (h.full_int l) hv.aestronglyMeasurable hu).1
  exact ht.const_mul _

#print axioms XuGap.Measured.Sea.Experiment.original
#print axioms XuGap.Measured.Sea.Experiment.order
#print axioms XuGap.Measured.Sea.Experiment.exact
#print axioms XuGap.Measured.Sea.Experiment.Prepared.integrable

end XuGap.Measured.Sea
