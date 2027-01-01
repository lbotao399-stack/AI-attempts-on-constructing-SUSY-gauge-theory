import Su2Spatial.FullOverlap

/-! A finite set of time labels gives an error bounded by the remaining absolute mass times the product of the source norms. No count of winding classes appears. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem time_tail {r : FixedRegulator} {F : Fin k → SourcePolynomial r}
    {h : (Fin k → ℤ) → ℂ} (hf : ∀ i, finiteTest r m (F i)) (hh : Summable (fun t => ‖h t‖))
    (S : Finset (Fin k → ℤ)) :
    testNorm r m (smearTime r F h - ∑ t ∈ S, h t • timeWord r F t) ≤
      ((∑' t, ‖h t‖) - ∑ t ∈ S, ‖h t‖) * ∏ i, testNorm r m (F i) := by
  classical
  let X := fun t => h t • timeWord r F t
  let M := ∏ i, testNorm r m (F i)
  have fx (t) : finiteTest r m (X t) := (time_word_bound F t hf).1.smul _
  have hx (t) : testNorm r m (X t) ≤ ‖h t‖ * M := by
    dsimp only [X]
    rw [test_smul (time_word_bound F t hf).1]
    exact mul_le_mul_of_nonneg_left (time_word_bound F t hf).2 (norm_nonneg _)
  have hs := (smear_bound hf hh).1
  have ht : Tendsto (fun T : Finset (Fin k → ℤ) =>
      testNorm r m ((∑ t ∈ T, X t) - smearTime r F h) +
        ((∑ t ∈ T, ‖h t‖) - ∑ t ∈ S, ‖h t‖) * M) atTop
      (𝓝 (0 + ((∑' t, ‖h t‖) - ∑ t ∈ S, ‖h t‖) * M)) :=
    (smear_limit hf hh).add ((hh.hasSum.sub_const _).mul_const _)
  rw [zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop S] with T hT
  have fT := (test_sum T X (fun t _ => fx t)).1
  have fd := test_sum (T \ S) X (fun t _ => fx t)
  have hi := fd.2.trans (Finset.sum_le_sum (fun t _ => hx t))
  conv_rhs at hi => rw [← Finset.sum_mul,Finset.sum_sdiff_eq_sub hT]
  have hp := test_triangle (hs.sub fT) fd.1
  conv_lhs at hp => rw [Finset.sum_sdiff_eq_sub hT,sub_add_sub_cancel]
  conv_rhs at hp => rw [← neg_sub,test_neg (fT.sub hs)]
  exact hp.trans (add_le_add le_rfl hi)

end Thermal.Su2Construction
end
