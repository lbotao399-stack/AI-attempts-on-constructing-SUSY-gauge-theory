import XuGap.AngularTests
import XuGap.WilsonWord

/-!
# One coefficient list for the Euclidean tests and the spatial ray

The source supplies one actual finite coefficient list and separately
bounded tested Euclidean errors. There is no equality of Euclidean and
spatial separated words or of their remainders.
-/
open Filter Topology MeasureTheory
noncomputable section
namespace XuGap

variable {Ω I V A H : Type*} [MeasurableSpace Ω]
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {P : Separated I V}

/-- Construct an angular word with the original Wilson coefficient list,
using the actual integrated Euclidean remainder. Bounds may depend on
the fixed angular test and separated probe. -/
def AngularWord.ofSharedWilson
    (U : WilsonWord H) (field : A → Fin U.n → V)
    (test : A → I → ℝ → ℂ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : A → I → ℝ → Ω → ℂ) (C δ : A → I → ℝ)
    (hd : ∀ a i, 0 < δ a i)
    (h : ∀ a i, ∀ᶠ t in atTop,
      test a i t - ∑ k, U.c k t • P.eval i (field a k) =
        ∫ w, R a i t w ∂μ)
    (hr : ∀ a i, ∀ᶠ t in atTop, ∀ᵐ w ∂μ,
      ‖R a i t w‖ ≤ C a i * Real.exp (-(δ a i) * t)) :
    AngularWord P A where
  n := U.n
  c := U.c
  field := field
  test := test
  rem a i := angular_remainder μ _ (R a i) (C a i) (δ a i)
    (hd a i) (h a i) (hr a i)

/-- A single weighted Euclidean error supplies every angular test.
The norm estimate on that common error is used before the finite part.
No differentiability of the error is required. -/
def AngularWord.ofCommonRemainder
    (U : WilsonWord H) (field : A → Fin U.n → V)
    (test : A → I → ℝ → ℂ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : ℝ → Ω → H) (L : A → I → Ω → H →L[ℂ] ℂ)
    (B : A → I → ℝ) (C δ : ℝ) (hd : 0 < δ)
    (hB : ∀ a i, 0 ≤ B a i)
    (hb : ∀ a i w, ‖L a i w‖ ≤ B a i)
    (h : ∀ a i, ∀ᶠ t in atTop,
      test a i t - ∑ k, U.c k t • P.eval i (field a k) =
        ∫ w, L a i w (R t w) ∂μ)
    (hr : ∀ᶠ t in atTop, ∀ᵐ w ∂μ,
      ‖R t w‖ ≤ C * Real.exp (-δ * t)) :
    AngularWord P A :=
  AngularWord.ofSharedWilson U field test μ
    (fun a i t w => L a i w (R t w))
    (fun a i => B a i * C) (fun _ _ => δ) (fun _ _ => hd) h (by
      intro a i
      filter_upwards [hr] with t ht
      filter_upwards [ht] with w hw
      calc
        _ ≤ B a i * ‖R t w‖ := (L a i w).le_of_opNorm_le (hb a i w) _
        _ ≤ B a i * (C * Real.exp (-δ * t)) :=
          mul_le_mul_of_nonneg_left hw (hB a i)
        _ = _ := by ring)

/-- The same finite coefficient index supplies the mean and angular
parts of a ray. Verify matching by testing the local tensor coefficient
at each index; no differentiated remainder is required. -/
theorem WilsonWord.match_shared_coefficients (U : WilsonWord H)
    (mean : Fin 2 → Fin U.n → V) (angular : Fin U.n → V)
    (u : Fin 2 → ℂ) (j : V →ₗ[ℂ] H)
    (hO : ∀ k, U.O k = j ((∑ i, u i • mean i k) + angular k))
    (t : ℝ) :
    (∑ k, U.c k t • U.O k) =
      j ((∑ i, u i • (∑ k, U.c k t • mean i k)) +
        (∑ k, U.c k t • angular k)) := by
  simp only [hO, map_sum, map_add, map_smul, smul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    smul_comm _ _ _

#print axioms XuGap.AngularWord.ofSharedWilson
#print axioms XuGap.AngularWord.ofCommonRemainder
#print axioms XuGap.WilsonWord.match_shared_coefficients

end XuGap
