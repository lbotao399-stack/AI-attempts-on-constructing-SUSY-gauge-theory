import OsSpinFrame
import OsSpinMove

/-!
# Space rotations act covariantly on the tangent translations and commute with Euclidean time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
variable {h : List L → ℂ} (k : SpinWords M h)

theorem spin_heat {P U} (r : Represents M S P U) :
    letI := S.normed
    letI := S.inner
    ∀ W : rotations →* (S.H ≃ₗᵢ[ℂ] S.H),
    (∀ A v, W A (S.read v) = S.read (k.rotate A v)) →
    ∀ A s v, W A (P s v) = P s (W A v) := by
  letI := S.normed
  letI := S.inner
  intro W j A s v
  let B := (W A).toContinuousLinearEquiv.toContinuousLinearMap
  have m : B * P s = P s * B := by
    apply on_span S.dense
    intro w
    change W A (P s (vector S w)) = P s (W A (S.read (atom w)))
    rw [heat_later r,vector,j,j,heat_read r]
    exact congrArg S.read (k.shift A (time s) (later M s) (later M s) (fun _ => rfl)
      (fun _ => by rw [turns_time];rfl) w)
  exact DFunLike.congr_fun m v

theorem spin_space {P U} (r : Represents M S P U) :
    letI := S.normed
    letI := S.inner
    ∀ W : rotations →* (S.H ≃ₗᵢ[ℂ] S.H),
    (∀ A v, W A (S.read v) = S.read (k.rotate A v)) →
    ∀ A, ∀ x : tangent, ∀ v, W A (U x v) = U (lorentz A.val x) (W A v) := by
  letI := S.normed
  letI := S.inner
  intro W j A x v
  let y : tangent := ⟨lorentz A.val x,(turn_coordinate A x).trans x.property⟩
  let B := (W A).toContinuousLinearEquiv.toContinuousLinearMap
  let V u := (U u).toContinuousLinearEquiv.toContinuousLinearMap
  have m : B * V x = V y * B := by
    apply on_span S.dense
    intro w
    change W A (U x (vector S w)) = U y (W A (S.read (atom w)))
    rw [space_along r,vector,j,j,shift_read r]
    exact congrArg S.read (k.shift A x (along M x) (along M y) (fun _ => rfl) (fun _ => rfl) w)
  exact DFunLike.congr_fun m v

#print axioms OsReflection.spin_heat
#print axioms OsReflection.spin_space
end OsReflection
