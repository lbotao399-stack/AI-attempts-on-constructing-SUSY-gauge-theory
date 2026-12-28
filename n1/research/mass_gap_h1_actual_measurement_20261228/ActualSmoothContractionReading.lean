import XuGap.LocalVariation

/-!
# Smooth bounded readings on the norm-retaining limit

This constructor needs only the actual graded core and a bounded
time-commutator tower preserving that core. It does not require a
cyclic/unique vacuum or a global physical OperatorLocality record.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H}
  {S : Superalgebra D} {g : Grading D} {r K : ℝ}

/-- Restrict a genuine bounded operator to the given invariant core. -/
def boundedCoreAction (B : H →L[ℂ] H) (h : ∀ v : D, B v ∈ D) :
    Module.End ℂ D :=
  (B.toLinearMap.domRestrict D).codRestrict D h

/-- The smooth limiting contraction and its exact bounded time
derivatives give a LocalReading. The uniform cost only uses the
contraction norm and first derivative, not the bounds at later orders. -/
def LocalReading.ofSmoothContraction
    (B : ℕ → H →L[ℂ] H) (hkeep : ∀ k (v : D), B k v ∈ D)
    (hsym : ∀ u v : H, ⟪B 0 u,v⟫_ℂ = ⟪u,B 0 v⟫_ℂ)
    (heven : Commute (B 0) g.sign)
    (hcontract : ‖B 0‖ ≤ 1) (hr : 0 ≤ r)
    (hcost : r * ‖B 1‖ ≤ K)
    (hdiff : ∀ k (v : D),
      (S.P 0 (boundedCoreAction (B k) (hkeep k) v) : H) =
      B k (S.P 0 v) + B (k+1) v) :
    LocalReading S g r K := by
  let T (k : ℕ) := boundedCoreAction (B k) (hkeep k)
  have hh (k : ℕ) (v : D) : S.P 0 (T k v) = T k (S.P 0 v) + T (k+1) v :=
    Subtype.ext (hdiff k v)
  refine {
    op := B 0
    act := T 0
    agrees := fun _ => rfl
    symmetric := ?_
    even := ?_
    contract := ?_
    derivative := ?_
    smooth := {
      tower := T
      base := rfl
      next := ?_
      estimate := ?_ } }
  · intro u v
    exact hsym u v
  · apply LinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun heven.eq (v : H))
  · intro v
    exact ((B 0).le_of_opNorm_le hcontract v).trans_eq (one_mul _)
  · intro v
    rw [oddDiff_apply, hh, add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left ((B 1).le_opNorm (v : H)) hr).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcost (norm_nonneg _))
  · intro k v
    simp only [Superalgebra.shiftEnergy, LinearMap.add_apply, Module.End.one_apply,
      map_add, hh, add_assoc]
  · intro k
    exact ⟨‖B k‖, norm_nonneg _, fun v => (B k).le_opNorm (v : H)⟩

#print axioms XuGap.boundedCoreAction
#print axioms XuGap.LocalReading.ofSmoothContraction

end XuGap
