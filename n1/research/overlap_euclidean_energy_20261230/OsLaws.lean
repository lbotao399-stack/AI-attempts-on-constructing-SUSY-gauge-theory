import OsDense
import OsTranslate

/-!
# Operator identities extend from their values on words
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

theorem unit_space (d : DenseRange q)
    (u : ∀ x w, U x (q (atom w)) = q (atom (along M x w))) : U 0 = 1 := by
  apply on_span d
  intro w
  rw [u,along_zero]
  rfl

theorem unit_time (d : DenseRange q)
    (p : ∀ t w, P t (q (atom w)) = q (atom (later M t w))) : P 0 = 1 := by
  apply on_span d
  intro w
  rw [p,later_zero]
  rfl

theorem add_space (d : DenseRange q)
    (u : ∀ x w, U x (q (atom w)) = q (atom (along M x w))) (x y) :
    U (x+y) = (U x).comp (U y) := by
  apply on_span d
  intro w
  rw [ContinuousLinearMap.comp_apply,u,u,u,along_add]

theorem add_time (d : DenseRange q)
    (p : ∀ t w, P t (q (atom w)) = q (atom (later M t w))) (s t) :
    P (s+t) = (P s).comp (P t) := by
  apply on_span d
  intro w
  rw [ContinuousLinearMap.comp_apply,p,p,p,later_add]

theorem commute (d : DenseRange q)
    (u : ∀ x w, U x (q (atom w)) = q (atom (along M x w)))
    (p : ∀ t w, P t (q (atom w)) = q (atom (later M t w))) (x t) :
    (U x).comp (P t) = (P t).comp (U x) := by
  apply on_span d
  intro w
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,u,p,p,u,mixed]

#print axioms OsReflection.unit_space
#print axioms OsReflection.unit_time
#print axioms OsReflection.add_space
#print axioms OsReflection.add_time
#print axioms OsReflection.commute
end OsReflection
