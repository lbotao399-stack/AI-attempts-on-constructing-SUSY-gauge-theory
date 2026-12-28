import XuGap.QuartetHaar
import XuGap.WeightedPairSum
import XuGap.PairBare

/-!
# Integrate before normalizing, also for the continuous loss estimate
-/

noncomputable section
open Finset MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary) (β : ℝ)
    {I : Type} [Fintype I] [DecidableEq I]

theorem PairBoundary.link_sub {F G : CBlock (FullSlot n) → ℝ} (hf : Continuous F)
    (hg : Continuous G) :
    b.linkIntegral β (fun D => F D - G D) =
    b.linkIntegral β F - b.linkIntegral β G := by
  rw [linkIntegral, linkIntegral, linkIntegral, ← integral_sub
    (b.weighted_integrable β hf) (b.weighted_integrable β hg)]
  simp only [weighted,mul_sub]

theorem PairBoundary.link_scale (a : ℝ) (F : CBlock (FullSlot n) → ℝ) :
    b.linkIntegral β (fun D => a * F D) = a * b.linkIntegral β F := by
  simp only [linkIntegral,weighted,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _)

omit [Fintype I] [DecidableEq I] in
theorem PairBoundary.link_sum (s : Finset I) {F : I → CBlock (FullSlot n) → ℝ}
    (hf : ∀ i, Continuous (F i)) :
    b.linkIntegral β (fun D => ∑ i ∈ s, F i D) =
    ∑ i ∈ s, b.linkIntegral β (F i) := by
  simp only [linkIntegral]
  rw [← integral_finset_sum s (fun i _ => b.weighted_integrable β (hf i))]
  simp only [weighted,mul_sum]

def retainedValue (bad : I → Finset I) (f : I → BoxSite n → ℝ)
    (D : CBlock (FullSlot n)) : ℝ :=
  outsidePairs bad (fun i j => plusPairValue D (f i) (f j))

theorem retainedValue_continuous (bad : I → Finset I) (f : I → BoxSite n → ℝ) :
    Continuous (retainedValue bad f) :=
  continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    plusPair_continuous _ _

theorem PairBoundary.link_outside (bad : I → Finset I) (f : I → BoxSite n → ℝ) :
    b.linkIntegral β (retainedValue bad f) =
    outsidePairs bad (fun i j => b.numerator β (f i) (f j)) := by
  have hf (i : I) : Continuous (fun D : CBlock (FullSlot n) =>
      ∑ j ∈ (bad i)ᶜ, plusPairValue D (f i) (f j)) :=
    continuous_finset_sum _ fun _ _ => plusPair_continuous _ _
  refine (b.link_sum β univ hf).trans ?_
  exact sum_congr rfl fun i _ => b.link_sum β (bad i)ᶜ
    (F := fun j (D : CBlock (FullSlot n)) => plusPairValue D (f i) (f j))
    (fun _ => plusPair_continuous _ _)

theorem PairBoundary.retained_scale (bad : I → Finset I) (f : I → BoxSite n → ℝ) (r : ℝ) :
    outsidePairs bad (fun i j => b.pairMean β (r • f i) (r • f j)) =
    r^2 * b.linkIntegral β (retainedValue bad f) / b.partition n β := by
  rw [b.link_outside]
  simp only [outsidePairs,pairMean,b.numerator_scale,sq,mul_sum,sum_div,mul_div_assoc]

end XuGap

#print axioms XuGap.PairBoundary.link_sub
#print axioms XuGap.PairBoundary.link_scale
#print axioms XuGap.PairBoundary.link_sum
#print axioms XuGap.retainedValue_continuous
#print axioms XuGap.PairBoundary.link_outside
#print axioms XuGap.PairBoundary.retained_scale
