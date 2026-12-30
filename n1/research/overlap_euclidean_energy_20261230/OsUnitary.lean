import OsLaws

/-!
# Opposite spatial translations make the contractions unitary
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : (Word R →₀ ℂ) →ₗ[ℂ] H}
variable {U : tangent → H →L[ℂ] H} {P : ℝ≥0 → H →L[ℂ] H}

theorem unitary (d : DenseRange q) (n : ∀ x, ‖U x‖ ≤ 1)
    (u : ∀ x w, U x (q (atom w)) = q (atom (along M x w))) :
    ∃ V : tangent → H ≃ₗᵢ[ℂ] H, ∀ x z, V x z = U x z := by
  have l (x z) : U (-x) (U x z) = z := by
    change (U (-x)).comp (U x) z = z
    rw [← add_space d u,neg_add_cancel,unit_space d u]
    rfl
  have m (x z) : ‖U x z‖ ≤ ‖z‖ :=
    (U x).le_opNorm z |>.trans ((mul_le_mul_of_nonneg_right (n x) (norm_nonneg z)).trans_eq
      (one_mul _))
  have e (x z) : ‖U x z‖ = ‖z‖ := by
    refine le_antisymm (m x z) ?_
    exact (congrArg norm (l x z).symm).trans_le (m (-x) _)
  let j (x) : H →ₗᵢ[ℂ] H := ⟨(U x).toLinearMap,e x⟩
  have s (x) : Function.Surjective (j x) := by
    intro z
    refine ⟨U (-x) z,?_⟩
    change (U x).comp (U (-x)) z = z
    rw [← add_space d u,add_neg_cancel,unit_space d u]
    rfl
  exact ⟨fun x => LinearIsometryEquiv.ofSurjective (j x) (s x),fun _ _ => rfl⟩

#print axioms OsReflection.unitary
end OsReflection
