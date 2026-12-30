import EbYShift

/-! Geometric sums in the two contractions 1 ± U. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {E : I → T.U.smooth}
variable {B : T.U.BorelCalculus}

def block (A : Module.End ℂ (I →₀ ℂ)) (m : ℕ) : Module.End ℂ (I →₀ ℂ) :=
  ∑ i ∈ Finset.range m, A ^ i

def low (A : Module.End ℂ (I →₀ ℂ)) (m : ℕ) : Module.End ℂ (I →₀ ℂ) :=
  1 - (1 - A)^m

theorem size_add (E : I → T.U.smooth) (x y : I →₀ ℂ) :
    size E (x+y) ≤ size E x + size E y := by
  unfold size
  rw [map_add,Submodule.coe_add]
  exact norm_add_le _ _

theorem size_sub (E : I → T.U.smooth) (x y : I →₀ ℂ) :
    size E (x-y) ≤ size E x + size E y := by
  unfold size
  rw [map_sub,Submodule.coe_sub]
  exact norm_sub_le _ _

theorem block_size (A : Module.End ℂ (I →₀ ℂ))
    (h : ∀ x, size E (A x) ≤ 2 * size E x) (m : ℕ) (x : I →₀ ℂ) :
    size E (block A m x) ≤ 2^m * size E x := by
  have d (k : ℕ) : size E ((A^k) x) ≤ 2^k * size E x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  induction m with
  | zero => simp [size,block]
  | succ m ih =>
    rw [show block A (m+1) = block A m + A^m from Finset.sum_range_succ _ _,
      LinearMap.add_apply]
    exact (size_add E _ _).trans ((add_le_add ih (d m)).trans_eq (by rw [pow_succ];ring))

theorem minus_size (g : ShiftedWords B C E) {t : ℝ≥0} (h : 0 < t) (m : ℕ) (x : I →₀ ℂ) :
    size E (block (1-shift C t) m x) ≤ 2^m * size E x := by
  refine block_size _ (fun y => ?_) _ _
  rw [LinearMap.sub_apply,Module.End.one_apply,two_mul]
  exact (size_sub E _ _).trans (add_le_add le_rfl (contract g h y))

theorem plus_size (g : ShiftedWords B C E) {t : ℝ≥0} (h : 0 < t) (m : ℕ) (x : I →₀ ℂ) :
    size E (block (1+shift C t) m x) ≤ 2^m * size E x := by
  refine block_size _ (fun y => ?_) _ _
  rw [LinearMap.add_apply,Module.End.one_apply,two_mul]
  exact (size_add E _ _).trans (add_le_add le_rfl (contract g h y))

#print axioms SlabTransfer.block
#print axioms SlabTransfer.low
#print axioms SlabTransfer.size_add
#print axioms SlabTransfer.size_sub
#print axioms SlabTransfer.block_size
#print axioms SlabTransfer.minus_size
#print axioms SlabTransfer.plus_size
end SlabTransfer
