import XuGap.OriginalShortSelectedCovRatioBudget851
import Mathlib.Data.Fintype.Pi
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix XuGap
open scoped Matrix BigOperators
variable {I τ:Type}[Fintype I][DecidableEq τ]
/-- Each actual ordered derivative occurrence is assigned to exactly
one original factor; its own order in that factor is preserved. -/
def originalShortJetFiber851 {k:ℕ}(S:Finset τ)(f:S→Fin k)(i:Fin k):Finset τ:=by
  classical
  exact S.filter fun t=>∃ ht:t∈S,f ⟨t,ht⟩=i
theorem originalShortJetFiber_subset851 {k:ℕ}(S:Finset τ)(f:S→Fin k)(i:Fin k):
    originalShortJetFiber851 S f i⊆S:=by
  classical
  exact Finset.filter_subset _ _
/-- Full actual derivative of the density linear residual (before the
common -1/g normalization). There is one off-window error factor
in EVERY Leibniz term, even when the derivative lands on it. -/
def originalShortLinearResidualJet851 (S:Finset τ)
    (A E B:Finset τ→Matrix I I ℝ)(j:Finset τ→I→ℝ)(i:I):ℝ:=by
  classical
  exact ∑ f:S→Fin 4,
    (((A (originalShortJetFiber851 S f 0))*(E (originalShortJetFiber851 S f 1))ᴴ*
      (B (originalShortJetFiber851 S f 2)))*ᵥ(j (originalShortJetFiber851 S f 3))) i
theorem originalShortLinearResidualJetBound851
    (S:Finset τ)(A E B:Finset τ→Matrix I I ℝ)(j:Finset τ→I→ℝ)
    (a e b t:ℝ)(he:0≤e)(hb:0≤b)(ht:0≤t)
    (hA:∀ Q⊆S,∀ i,∑ k,|A Q i k|≤a)
    (hE:∀ Q⊆S,∀ k,∑ i,|E Q i k|≤e)
    (hB:∀ Q⊆S,∀ i,∑ k,|B Q i k|≤b)
    (hJ:∀ Q⊆S,∀ i,|j Q i|≤t)(i:I):
    |originalShortLinearResidualJet851 S A E B j i|≤(4:ℝ)^S.card*(a*e*b*t):=by
  classical
  unfold originalShortLinearResidualJet851
  calc
    _≤∑ f:S→Fin 4,|(((A (originalShortJetFiber851 S f 0))*(E (originalShortJetFiber851 S f 1))ᴴ*
      (B (originalShortJetFiber851 S f 2)))*ᵥ(j (originalShortJetFiber851 S f 3))) i|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _f:S→Fin 4,a*e*b*t:=by
      apply Finset.sum_le_sum
      intro f _
      let P:=originalShortJetFiber851 S f 0
      let Q:=originalShortJetFiber851 S f 1
      let U:=originalShortJetFiber851 S f 2
      let V:=originalShortJetFiber851 S f 3
      have hp:P⊆S:=originalShortJetFiber_subset851 S f 0
      have hq:Q⊆S:=originalShortJetFiber_subset851 S f 1
      have hu:U⊆S:=originalShortJetFiber_subset851 S f 2
      have hv:V⊆S:=originalShortJetFiber_subset851 S f 3
      have hEr:∀ i,∑ k,|((E Q)ᴴ) i k|≤e:=by intro i;simpa [Matrix.conjTranspose_apply] using hE Q hq i
      have hAB:=originalRealRowsMul944 ((A P)*(E Q)ᴴ) (B U) (a*e) b hb
        (originalRealRowsMul944 (A P) (E Q)ᴴ a e he (hA P hp) hEr) (hB U hu)
      exact originalShortRealMatrixVecRow851 _ _ (a*e*b) t ht hAB (hJ V hv) i
    _=_:=by simp [Fintype.card_pi,nsmul_eq_mul]
/-- True quadratic ratio error's differentiated three-factor term:
the same occurrence assignment to original precision, one
off-window error adjoint, full inverse. -/
def originalShortCovResidualJet851 (S:Finset τ)
    (A E B:Finset τ→Matrix I I ℝ):Matrix I I ℝ:=by
  classical
  exact ∑ f:S→Fin 3,A (originalShortJetFiber851 S f 0)*
    (E (originalShortJetFiber851 S f 1))ᴴ*B (originalShortJetFiber851 S f 2)
theorem originalShortCovResidualJetRow851
    (S:Finset τ)(A E B:Finset τ→Matrix I I ℝ)(a e b:ℝ)(he:0≤e)(hb:0≤b)
    (hA:∀ Q⊆S,∀ i,∑ k,|A Q i k|≤a)
    (hE:∀ Q⊆S,∀ k,∑ i,|E Q i k|≤e)
    (hB:∀ Q⊆S,∀ i,∑ k,|B Q i k|≤b)(i:I):
    ∑ k,|originalShortCovResidualJet851 S A E B i k|≤(3:ℝ)^S.card*(a*e*b):=by
  classical
  unfold originalShortCovResidualJet851
  calc
    _≤∑ k,∑ f:S→Fin 3,|(A (originalShortJetFiber851 S f 0)*
      (E (originalShortJetFiber851 S f 1))ᴴ*B (originalShortJetFiber851 S f 2)) i k|:=by
        apply Finset.sum_le_sum
        intro k _
        rw [Matrix.sum_apply]
        exact Finset.abs_sum_le_sum_abs _ _
    _=∑ f:S→Fin 3,∑ k,|(A (originalShortJetFiber851 S f 0)*
      (E (originalShortJetFiber851 S f 1))ᴴ*B (originalShortJetFiber851 S f 2)) i k|:=Finset.sum_comm
    _≤∑ _f:S→Fin 3,a*e*b:=by
      apply Finset.sum_le_sum
      intro f _
      let P:=originalShortJetFiber851 S f 0
      let Q:=originalShortJetFiber851 S f 1
      let U:=originalShortJetFiber851 S f 2
      have hp:P⊆S:=originalShortJetFiber_subset851 S f 0
      have hq:Q⊆S:=originalShortJetFiber_subset851 S f 1
      have hu:U⊆S:=originalShortJetFiber_subset851 S f 2
      have hEr:∀ i,∑ k,|((E Q)ᴴ) i k|≤e:=by intro i;simpa [Matrix.conjTranspose_apply] using hE Q hq i
      exact originalRealRowsMul944 ((A P)*(E Q)ᴴ) (B U) (a*e) b hb
        (originalRealRowsMul944 (A P) (E Q)ᴴ a e he (hA P hp) hEr) (hB U hu) i
    _=_:=by simp [Fintype.card_pi,nsmul_eq_mul]
/-- Same actual differentiated three-factor defect in the reverse
column budget; no reorientation of the source coefficient. -/
theorem originalShortCovResidualJetCol851
    (S:Finset τ)(A E B:Finset τ→Matrix I I ℝ)(a e b:ℝ)(ha:0≤a)(he:0≤e)
    (hA:∀ Q⊆S,∀ k,∑ i,|A Q i k|≤a)
    (hE:∀ Q⊆S,∀ i,∑ k,|E Q i k|≤e)
    (hB:∀ Q⊆S,∀ k,∑ i,|B Q i k|≤b)(k:I):
    ∑ i,|originalShortCovResidualJet851 S A E B i k|≤(3:ℝ)^S.card*(a*e*b):=by
  classical
  unfold originalShortCovResidualJet851
  calc
    _≤∑ i,∑ f:S→Fin 3,|(A (originalShortJetFiber851 S f 0)*
      (E (originalShortJetFiber851 S f 1))ᴴ*B (originalShortJetFiber851 S f 2)) i k|:=by
        apply Finset.sum_le_sum
        intro i _
        rw [Matrix.sum_apply]
        exact Finset.abs_sum_le_sum_abs _ _
    _=∑ f:S→Fin 3,∑ i,|(A (originalShortJetFiber851 S f 0)*
      (E (originalShortJetFiber851 S f 1))ᴴ*B (originalShortJetFiber851 S f 2)) i k|:=Finset.sum_comm
    _≤∑ _f:S→Fin 3,a*e*b:=by
      apply Finset.sum_le_sum
      intro f _
      let P:=originalShortJetFiber851 S f 0
      let Q:=originalShortJetFiber851 S f 1
      let U:=originalShortJetFiber851 S f 2
      have hp:P⊆S:=originalShortJetFiber_subset851 S f 0
      have hq:Q⊆S:=originalShortJetFiber_subset851 S f 1
      have hu:U⊆S:=originalShortJetFiber_subset851 S f 2
      have hEc:∀ k,∑ i,|((E Q)ᴴ) i k|≤e:=by intro k;simpa [Matrix.conjTranspose_apply] using hE Q hq k
      exact originalRealColsMul944 ((A P)*(E Q)ᴴ) (B U) (a*e) b (mul_nonneg ha he)
        (originalRealColsMul944 (A P) (E Q)ᴴ a e ha (hA P hp) hEc) (hB U hu) k
    _=_:=by simp [Fintype.card_pi,nsmul_eq_mul]
#print axioms originalShortCovResidualJetCol851
#print axioms originalShortLinearResidualJetBound851
#print axioms originalShortCovResidualJetRow851
end
end XuGap.NativeSchwartz
