import XuGap.OriginalNativeWholePredictorRoster944
import XuGap.ActualStationaryCompleteRawRead944

/-! Actual original §11.1 uniform pre-eligibility reference
conversion. Use once, at fixed raw U, BEFORE sector/coordinate
substitution. Thereafter the same paid likelihood remains in
the component integrand; no fixed-U elimination after U depends
on tags. Tree probabilities are unchanged. -/
namespace XuGap.OriginalActualPredictorReferenceLikelihood432
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (Config Link Site)
open scoped BigOperators
noncomputable section
variable {n m : ℕ} {A B T : Type}
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def originalActualTagReference432
    (t : Config n → (Site m → A) → (Link m → B) → T → ℝ)
    (U : Config n) (r : OriginalWholeTag944 m A B T) : ℝ :=
  (∏ y : Site m, (Fintype.card A : ℝ)⁻¹) *
  (∏ e : Link m, (Fintype.card B : ℝ)⁻¹) *
  t U r.1 r.2.1 r.2.2

def originalActualTagLikelihood432
    (s : Config n → Site m → A → ℝ)
    (b : Config n → (Site m → A) → Link m → B → ℝ)
    (U : Config n) (r : OriginalWholeTag944 m A B T) : ℝ :=
  (∏ y : Site m, (Fintype.card A : ℝ) * s U y (r.1 y)) *
  (∏ e : Link m, (Fintype.card B : ℝ) * b U r.1 e (r.2.1 e))

theorem originalActualTag_reference_conversion432
    (s : Config n → Site m → A → ℝ)
    (b : Config n → (Site m → A) → Link m → B → ℝ)
    (t : Config n → (Site m → A) → (Link m → B) → T → ℝ)
    (U : Config n) (r : OriginalWholeTag944 m A B T) :
    originalActualTagReference432 t U r *
      originalActualTagLikelihood432 s b U r =
      originalWholeWeight944 s b t U r := by
  classical
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hS :
      (∏ y : Site m, (Fintype.card A : ℝ)⁻¹) *
        (∏ y : Site m, (Fintype.card A : ℝ) * s U y (r.1 y)) =
        ∏ y : Site m, s U y (r.1 y) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro y hy
    rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  have hQ :
      (∏ e : Link m, (Fintype.card B : ℝ)⁻¹) *
        (∏ e : Link m, (Fintype.card B : ℝ) * b U r.1 e (r.2.1 e)) =
        ∏ e : Link m, b U r.1 e (r.2.1 e) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e he
    rw [← mul_assoc, inv_mul_cancel₀ hB, one_mul]
  unfold originalActualTagReference432 originalActualTagLikelihood432
    originalWholeWeight944
  calc
    _ = ((∏ y : Site m, (Fintype.card A : ℝ)⁻¹) *
          (∏ y : Site m, (Fintype.card A : ℝ) * s U y (r.1 y))) *
        ((∏ e : Link m, (Fintype.card B : ℝ)⁻¹) *
          (∏ e : Link m, (Fintype.card B : ℝ) * b U r.1 e (r.2.1 e))) *
        t U r.1 r.2.1 r.2.2 := by ring
    _ = _ := by rw [hS, hQ]

open MeasureTheory
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)

/-- Exact actual complete raw reader in reference coordinates.
The observed complete tag is passed to out unchanged. Its paid
likelihood remains INSIDE the same complete read. -/
theorem originalActualCompleteRawReferenceRead432
    [Fintype T] {K : Type*} [Fintype K] {S O : Type*} {y : ℝ}
    (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (F : O → ℂ) (x : S) :
    D.read F x =
      ∑ r : OriginalWholeTag944 m A B T,
        (∫ V : K → SU2, F (D.out x r V) *
          (originalRawRosterDensity944 y (D.Q x r) V : ℂ)
          ∂(Measure.pi fun _ : K => gaugeHaar)) *
        (originalActualTagReference432 (D.t x) (D.U x) r : ℂ) *
        (originalActualTagLikelihood432 (D.s x) (D.b x) (D.U x) r : ℂ) := by
  unfold CompleteRawStep.read
  apply Finset.sum_congr rfl
  intro r hr
  rw [← originalActualTag_reference_conversion432 (D.s x) (D.b x)
      (D.t x) (D.U x) r, Complex.ofReal_mul, mul_assoc]

end
end XuGap.OriginalActualPredictorReferenceLikelihood432
#print axioms XuGap.OriginalActualPredictorReferenceLikelihood432.originalActualTag_reference_conversion432

#print axioms XuGap.OriginalActualPredictorReferenceLikelihood432.originalActualCompleteRawReferenceRead432
