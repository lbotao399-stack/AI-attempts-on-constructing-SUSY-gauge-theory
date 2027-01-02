import OriginalActualWickLetterWeight851

/-! Exchange a single occurrence class with an independent finite class. This counts a pair at its two actual endpoints without a second choice at the receiving slot. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S K Y : Type} [DecidableEq S] [DecidableEq K]

def swapClass (i : S) : ((S → K) × K) ≃ ((S → K) × K) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

variable [Fintype S] [Fintype K]

omit [DecidableEq K] in
theorem sum_at (i : S) (H : (S → K) → ℂ) :
    (Fintype.card K : ℂ) * (∑ τ, H τ) =
      ∑ τ : S → K, ∑ k, H (Function.update τ i k) := by
  have p := (swapClass (K := K) i).sum_comp (fun z => H z.1)
  simpa only [Fintype.sum_prod_type, swapClass, Equiv.coe_fn_mk, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] using p.symm

omit [DecidableEq K] in
theorem sum_open (i : S) (F : K → ℂ) (G : (S → K) → ℂ)
    (h : ∀ τ k, G (Function.update τ i k) = G τ) :
    (Fintype.card K : ℂ) * (∑ τ, F (τ i) * G τ) = (∑ k, F k) * (∑ τ, G τ) := by
  rw [sum_at i]
  simp only [Function.update_self, h, ← Finset.sum_mul, ← Finset.mul_sum]

def pairClass (c : S → S → K → ℂ) (τ : S → K) (i j : S) : ℂ :=
  if τ i = τ j then c i j (τ i) else 0

theorem sum_receiver (c : S → S → K → ℂ) (i j : S) (ne : i ≠ j) (G : (S → K) → ℂ)
    (h : ∀ τ k, G (Function.update τ j k) = G τ) :
    (Fintype.card K : ℂ) * (∑ τ, pairClass c τ i j * G τ) = ∑ τ, c i j (τ i) * G τ := by
  rw [sum_at j]
  simp only [pairClass, Function.update_of_ne ne, Function.update_self, h, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem sum_pair (c : S → S → K → ℂ) (i j : S) (ne : i ≠ j) (G : (S → K) → ℂ)
    (hi : ∀ τ k, G (Function.update τ i k) = G τ)
    (hj : ∀ τ k, G (Function.update τ j k) = G τ) :
    (Fintype.card K : ℂ)^2 * (∑ τ, pairClass c τ i j * G τ) =
      (∑ k, c i j k) * (∑ τ, G τ) := by
  rw [sq, mul_assoc, sum_receiver c i j ne G hj, sum_open i (c i j) G hi]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.swapClass
#print axioms XuGap.SignedRows.sum_at
#print axioms XuGap.SignedRows.sum_open
#print axioms XuGap.SignedRows.pairClass
#print axioms XuGap.SignedRows.sum_receiver
#print axioms XuGap.SignedRows.sum_pair
