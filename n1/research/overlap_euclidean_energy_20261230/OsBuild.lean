import OsRates
import OsEstimate
import OsFactor

/-!
# Construct the bounded operators from the hierarchy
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

theorem operators [CompleteSpace H] (r : Regular M h) (d : DenseRange q)
    (a : ∀ u v, ⟪q u,q v⟫_ℂ = form (kernel R h) u v) :
    ∃ (U : tangent → H →L[ℂ] H) (P : ℝ≥0 → H →L[ℂ] H),
      (∀ x, ‖U x‖ ≤ 1) ∧ (∀ t, ‖P t‖ ≤ 1) ∧
      (∀ x w, U x (q (atom w)) = q (atom (along M x w))) ∧
      ∀ t w, P t (q (atom w)) = q (atom (later M t w)) := by
  have k := contraction a (later M) (funext (later_zero M)) (double r) (bounded r)
  choose U p u using fun x => OsReflection.extend q (q.comp (push (along M x))) d
    (fun w => (same_norm a _ (space_pair r x) w).le)
  choose P e b using fun t => OsReflection.extend q (q.comp (push (later M t))) d (fun w => k w t)
  refine ⟨U,P,p,e,?_,?_⟩
  · intro x w
    rw [u,LinearMap.comp_apply,push_atom]
  · intro t w
    rw [b,LinearMap.comp_apply,push_atom]

#print axioms OsReflection.operators
end OsReflection
