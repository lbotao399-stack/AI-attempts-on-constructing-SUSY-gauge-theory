import Mathlib.Order.Partition.Finpartition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Monoid

/-!
# Ordered finite cumulants for the Step 14 product estimates

In each partition the blocks are read in order of first occurrence, preserving
the order inside every block. Only inversions of two odd slots carry a minus
sign. The projection onto a block is taken before the connected subtraction.
The proof is algebraic and requires neither a Gaussian covariance inverse nor
a lower bound for a compensated vacuum.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.OrderedCumulants
open Finset Filter
open scoped Topology

variable {k : ℕ}

/-- Koszul sign of the shuffle from the input order to the ordered blocks. -/
def sign (odd : Fin k → Prop) {I : Finset (Fin k)} (π : Finpartition I) : ℂ := by
  classical
  exact (-1 : ℂ) ^ (∑ A ∈ π.parts, ∑ B ∈ π.parts,
    if A.min < B.min then
      ∑ i ∈ A, ∑ j ∈ B, if j < i ∧ odd i ∧ odd j then 1 else 0
    else 0 : ℕ)

@[simp] theorem norm_sign (odd : Fin k → Prop) {I : Finset (Fin k)} (π : Finpartition I) :
    ‖sign odd π‖ = 1 := by
  simp [sign]

private theorem smaller {I : Finset (Fin k)} (π : Finpartition I)
    (hp : π ≠ ⊤) {J : Finset (Fin k)} (hj : J ∈ π.parts) : J.card < I.card := by
  apply card_lt_card
  refine ⟨π.subset hj, fun h => hp ?_⟩
  refine le_antisymm le_top ?_
  intro A hA
  rw [mem_singleton.mp (Finpartition.parts_top_subset I hA)]
  exact ⟨J, hj, h⟩

private theorem top_parts {I : Finset (Fin k)} (hi : I.Nonempty) :
    (⊤ : Finpartition I).parts = {I} := by
  have ha := Finpartition.parts_top_subset I
  obtain ⟨J,hJ⟩ := (⊤ : Finpartition I).parts_nonempty hi.ne_empty
  exact Subset.antisymm ha (singleton_subset_iff.mpr ((mem_singleton.mp (ha hJ)) ▸ hJ))

/-- Triangular inversion on ordered subwords. The empty connected coefficient is
set to zero. No coefficient occurs in its own right-hand side. -/
def connected (odd : Fin k → Prop) (M : Finset (Fin k) → ℂ) (I : Finset (Fin k)) : ℂ :=
  if I.Nonempty then
    M I - ∑ π ∈ (univ : Finset (Finpartition I)).erase ⊤, sign odd π *
      ∏ J ∈ π.parts, if _h : J.card < I.card then connected odd M J else 0
  else 0
termination_by I.card

theorem connected_eq (odd : Fin k → Prop) (M : Finset (Fin k) → ℂ)
    {I : Finset (Fin k)} (hi : I.Nonempty) :
    connected odd M I = M I - ∑ π ∈ (univ : Finset (Finpartition I)).erase ⊤,
      sign odd π * ∏ J ∈ π.parts, connected odd M J := by
  rw [connected, if_pos hi]
  refine congrArg (M I - ·) <| sum_congr rfl fun π hp => ?_
  refine congrArg (sign odd π * ·) <| prod_congr rfl fun J hj => ?_
  exact dif_pos (smaller π (mem_erase.mp hp).1 hj)

/-- Exact graded expansion on every nonempty ordered subword. -/
theorem expand (odd : Fin k → Prop) (M : Finset (Fin k) → ℂ)
    {I : Finset (Fin k)} (hi : I.Nonempty) :
    M I = ∑ π : Finpartition I, sign odd π * ∏ J ∈ π.parts, connected odd M J := by
  rw [← add_sum_erase _ _ (mem_univ (⊤ : Finpartition I))]
  have hs : sign odd (⊤ : Finpartition I) = 1 := by simp [sign, top_parts hi]
  rw [hs, one_mul, top_parts hi, prod_singleton, connected_eq odd M hi, sub_add_cancel]

/-- No extra loss of seminorm order. A common comparison constant is paid at
most once per slot, independently of both volume and cutoff depth. -/
theorem expansion_bound (odd : Fin k → Prop) (M : Finset (Fin k) → ℂ)
    {I : Finset (Fin k)} (hi : I.Nonempty)
    (w : Finset (Fin k) → ℝ) (C : ℝ)
    (hw : ∀ J ⊆ I, J.Nonempty → 0 ≤ w J)
    (hc : ∀ J ⊆ I, J.Nonempty → ‖connected odd M J‖ ≤ C * w J) :
    ∃ f : Finpartition I → ℂ, M I = ∑ π, f π ∧
      ∀ π, ‖f π‖ ≤ (max 1 C) ^ I.card * ∏ J ∈ π.parts, w J := by
  refine ⟨fun π => sign odd π * ∏ J ∈ π.parts, connected odd M J, expand odd M hi, fun π => ?_⟩
  rw [norm_mul, norm_sign, one_mul, norm_prod]
  have hn : ∀ J ∈ π.parts, 0 ≤ w J :=
    fun J hj => hw J (π.subset hj) (π.nonempty_of_mem_parts hj)
  calc
    _ ≤ ∏ J ∈ π.parts, (max 1 C * w J) := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) fun J hj => ?_
      exact (hc J (π.subset hj) (π.nonempty_of_mem_parts hj)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) (hn J hj))
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_max_left 1 C) π.card_parts_le_card) (prod_nonneg hn)

/-- The same subsequence works for full and connected quantities. No
period-dependent thinning or exchange of limits is used. -/
theorem tendsto_iff {α : Type*} {F : Filter α} (odd : Fin k → Prop)
    (M : α → Finset (Fin k) → ℂ) (L : Finset (Fin k) → ℂ) :
    (∀ I, I.Nonempty → Tendsto (fun n => M n I) F (𝓝 (L I))) ↔
    (∀ I, I.Nonempty → Tendsto (fun n => connected odd (M n) I) F (𝓝 (connected odd L I))) := by
  constructor
  · intro h I
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      intro hi
      simp_rw [connected_eq odd _ hi]
      refine (h I hi).sub (tendsto_finsetSum _ fun π hp => tendsto_const_nhds.mul ?_)
      refine tendsto_finsetProd _ fun J hj => ih J ?_ (π.nonempty_of_mem_parts hj)
      exact ⟨π.subset hj, fun ht => (smaller π (mem_erase.mp hp).1 hj).not_ge
        (card_le_card ht)⟩
  · intro h I hi
    simp_rw [expand odd _ hi]
    exact tendsto_finsetSum _ fun π _ => tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun J hj => h J (π.nonempty_of_mem_parts hj))

end Paper.OrderedCumulants
