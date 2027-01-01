import Su2Construction.WickContact
import Su2Construction.WickExpansion
import Su2Construction.DegreeCost
import Su2Construction.TestSums

/-! Cost of all terms of the exact Wick expansion at arbitrary degree.
Every deleted pair pays for its contraction with its own two row lengths. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {k : ℕ}

theorem measurable_contact (u v : SourceRow r) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun U => contactForm r.geometry.n (u U) (v U)) := by
  simp only [contact_read,dotProduct]
  have hw : Measurable (fun U => u U ᵥ* (-charge⁻¹ : Op r.geometry.n)) :=
    (continuous_id.matrix_vecMul (continuous_const (y := (-charge⁻¹ : Op r.geometry.n)))).measurable.comp hu
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_iff.mp hw i).mul
    (measurable_pi_iff.mp hv i)

theorem chart_expansion (z : ℂ) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin (k+2) → r.slots → ℂ) :
    chart r z (insertion r c f) =
      (fun U => gen (f U 0)) *
        chart r z (insertion r c (fun U (i : Fin (k+1)) => f U i.succ)) -
      z • ∑ j : Fin (k+1), chart r z (insertion r
        (fun U => c U * ((-1:ℂ)^j.val * contactForm r.geometry.n (f U 0) (f U j.succ)))
        (fun U i => f U (j.succAbove i).succ)) := by
  funext U
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Finset.sum_apply,chart,insertion,
    map_smul,wick_expansion,smul_sub,Algebra.mul_smul_comm]
  rw [smul_comm (c U) z,Finset.smul_sum]
  simp only [smul_smul]

theorem wick_word_cost (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1)
    (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
    (C : ℝ) (L : Fin k → ℝ) (hc : Measurable c) (hf : Measurable f)
    (hC : 0 ≤ C) (hL : ∀ i, 0 ≤ L i)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i) :
    Presentation r μ (chart r z (insertion r c f))
      (contactCost μ k * (C * ∏ i, (Real.sqrt μ⁻¹ * L i))) := by
  induction k using Nat.strong_induction_on generalizing c C with
  | h k ih =>
    match k with
    | 0 =>
      rw [contactCost,one_mul]
      exact (Presentation.word c f C L hc hf hC hL bc bf).agree fun U _ => by
        simp only [insertion,chart,blade_nil,map_smul,wick_one]
    | 1 =>
      rw [contactCost,one_mul]
      exact (Presentation.word c f C L hc hf hC hL bc bf).agree fun U _ => by
        simp only [insertion,chart,map_smul,wick_single]
    | k+2 =>
      rw [chart_expansion,← cost_split]
      refine Presentation.sub (.mul (.letter (fun U => f U 0) _ (measurable_pi_iff.mp hf _)
        (hL _) (fun U ha => bf U ha _)) ?_) ?_
      · exact ih (k+1) (by omega) c _ C _ hc (measurable_pi_iff.mpr fun i =>
          measurable_pi_iff.mp hf i.succ) hC (fun i => hL i.succ) bc
          (fun U ha i => bf U ha i.succ)
      · have hs : ∀ {X : SourcePolynomial r} {b}, Presentation r μ X b →
            Presentation r μ (z • X) b := fun h => by simpa only [hz,one_mul] using h.smul z
        apply hs
        refine Presentation.sum _ _ _ fun j _ => ?_
        rw [← pair_cost hp C L j]
        refine ih k (by omega) _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
        · exact hc.mul (measurable_const.mul (measurable_contact _ _
            (measurable_pi_iff.mp hf 0) (measurable_pi_iff.mp hf j.succ)))
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mp hf (j.succAbove i).succ
        · exact mul_nonneg hC (mul_nonneg (hL _) (hL _))
        · exact fun _ => hL _
        · intro U ha
          rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
          exact mul_le_mul (bc U ha) ((contact_length _ _ r.geometry.even).trans
            (mul_le_mul (bf U ha 0) (bf U ha j.succ) (len_nonneg _) (hL 0)))
              (norm_nonneg _) hC
        · exact fun U ha i => bf U ha _

end XuGap.Su2Construction
end
