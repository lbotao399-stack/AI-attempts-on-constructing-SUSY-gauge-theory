import EbCClaim
import EbWSums

/-! Transfer entrywise limits of finite arrays and their sums to finite
word combinations. The cardinality of an array may vary during the limit. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer
namespace SlabCoefficients
variable {I : Type}

theorem sum_form {m : ℕ} (A : Fin m → I → I → ℂ) (x y : I →₀ ℂ) :
    form (fun j i => ∑ k, A k j i) y x = ∑ k, form (A k) y x := by
  have e : (fun j i => ∑ k, A k j i) = ∑ k, A k := by
    funext j i
    simp only [Finset.sum_apply]
  rw [e]
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp [form]
  | @insert k s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,kernel_add,ih]

theorem limit_form {A : I → I → ℂ} {M : ℕ → I → I → ℂ}
    (h : ∀ j i, Tendsto (fun n => M n j i) atTop (𝓝 (A j i))) (x y : I →₀ ℂ) :
    Tendsto (fun n => form (M n) y x) atTop (𝓝 (form A y x)) := by
  unfold form Finsupp.sum
  apply tendsto_finset_sum
  intro j _
  apply tendsto_finset_sum
  intro i _
  exact ((h j i).const_mul _).const_mul _

#print axioms SlabCoefficients.sum_form
#print axioms SlabCoefficients.limit_form
end SlabCoefficients
