import SignedRows.TableSum

/-! A label at the emitting occurrence determines the label at the receiving occurrence. The label sets may have different cardinalities. The exchange removes one dummy choice from an unrestricted sum. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S Y : Type} [DecidableEq S] {K : S → Type}

def exchange (i : S) : ((∀ j, K j) × K i) ≃ ((∀ j, K j) × K i) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

variable [Fintype S] [∀ i, Fintype (K i)]

theorem update_sum (i : S) (H : (∀ j, K j) → ℂ) :
    (Fintype.card (K i) : ℂ) * (∑ τ, H τ) =
      ∑ τ : ∀ j, K j, ∑ t, H (Function.update τ i t) := by
  have p := (exchange (K := K) i).sum_comp (fun z => H z.1)
  simpa only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] using p.symm

theorem single_sum (i : S) (F : K i → ℂ) (G : (∀ j, K j) → ℂ)
    (h : ∀ τ k, G (Function.update τ i k) = G τ) :
    (Fintype.card (K i) : ℂ) * (∑ τ, F (τ i) * G τ) = (∑ k, F k) * (∑ τ, G τ) := by
  rw [update_sum i]
  simp only [Function.update_self, h, ← Finset.sum_mul, ← Finset.mul_sum]

theorem double_sum (i j : S) (ne : i ≠ j) (F : K i → K j → ℂ) (G : (∀ i, K i) → ℂ)
    (hi : ∀ τ k, G (Function.update τ i k) = G τ)
    (hj : ∀ τ k, G (Function.update τ j k) = G τ) :
    (Fintype.card (K i) : ℂ) * (Fintype.card (K j) * (∑ τ, F (τ i) (τ j) * G τ)) =
      (∑ p, ∑ q, F p q) * (∑ τ, G τ) := by
  rw [update_sum j]
  simp only [Function.update_self, Function.update_of_ne ne, hj, ← Finset.sum_mul]
  exact single_sum i (fun p => ∑ q, F p q) G hi

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.exchange
#print axioms XuGap.RetainedPaths.update_sum
#print axioms XuGap.RetainedPaths.single_sum
#print axioms XuGap.RetainedPaths.double_sum
