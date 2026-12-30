import XuGap.SeaPayment
import XuGap.SeaConvergence

/-!
# Sufficient bound on one physical signed pair per changed row
-/

noncomputable section
open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.Measured.Window
namespace XuGap.Measured.Sea

attribute [local instance] Trial.nz Trial.space

variable {I : Type} {θ : ℝ} {T : ℕ → Trial I} {l : List I}

theorem of_chiral_pairs
    (hs : Scales θ (fun k => (T k).p) (fun k => (T k).S.m))
    (he : ∀ᶠ k in atTop, (T k).S.Prepared (T k).p)
    (hm : ∀ᶠ k in atTop, (T k).S.m ≤ 1/2)
    (c : ∀ k, I → (T k).Ω → Line (T k).n)
    (hc : ∀ i, ∀ᶠ k in atTop, ∀ z, (T k).S.diff i z = (c k i z).row)
    (ha : ∀ i, Rapid θ (fun k => ‖(T k).S.pairMean (c k i)‖))
    (hb : ∃ B, ∀ᶠ k in atTop, ∀ a, List.Sublist a l →
      (∫ z, ‖((T k).S.draw z).full a‖ ∂(T k).S.μ) ≤ B) :
    Estimates θ T l := by
  refine ⟨hs,he,?_,hb⟩
  intro i
  apply ((controlled_const hs.exponent 2).rapid_mul (ha i)).mono
  filter_upwards [hm,hc i] with k hk hi
  rw [abs_of_nonneg ((T k).S.average_nonneg i)]
  exact ((T k).S.mean_control i (c k i) hi hk).trans (le_abs_self _)

#print axioms XuGap.Measured.Sea.of_chiral_pairs

end XuGap.Measured.Sea
