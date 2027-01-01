import ChargeLimit.WhitneyProjection
import ChargeLimit.WhitneyLinear

/-! The exact Wilson quadratic Schur problem on the constrained fiber.
Only the minimizing curl is unique before relative gauge fixing. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def minimizing (N : ℕ+) : Edges N →ₗ[ℝ] Faces (N*2) :=
  (residual (vertical N)).comp ((exterior (N*2)).comp (prolong N))

def schur (A : Edges N) := action (minimizing N A)

theorem attained (A : Edges N) : ∃ a : Edges (N*2), down a = A ∧ curl a = minimizing N A := by
  obtain ⟨v,hv,he⟩ := vertical_iff.mp (part_mem (vertical N) (curl (up A)))
  exact ⟨up A-v,by rw [down_sub,down_up,hv,sub_zero],by rw [curl_sub,he]; rfl⟩

theorem normal (A : Edges N) {Z : Faces (N*2)} (h : Z ∈ vertical N) :
    pairFaces (minimizing N A) Z = 0 :=
  stationarity _ (curl (up A)) h

lemma difference (ha : down a = A) : curl a - minimizing N A ∈ vertical N := by
  obtain ⟨v,hv,he⟩ := attained A
  exact vertical_iff.mpr ⟨a-v,by rw [down_sub,ha,hv,sub_self],by rw [curl_sub,he]⟩

theorem pythagoras (ha : down a = A) :
    energy a = schur A + action (curl a - minimizing N A) := by
  have he := normal A (difference ha)
  rw [sub_right,self,symmetry] at he
  rw [energy,schur,subtract]
  linarith only [he]

theorem minimal (ha : down a = A) : schur A ≤ energy a := by
  rw [pythagoras ha]
  exact le_add_of_nonneg_right (positive _)

theorem equality (ha : down a = A) :
    energy a = schur A ↔ curl a = minimizing N A := by
  constructor
  · intro he
    exact sub_eq_zero.mp (definite (by linarith only [he,pythagoras ha] :
      action (curl a - minimizing N A) = 0))
  intro he
  rw [energy,he,schur]

theorem bounds (A : Edges N) : energy A / 4 ≤ schur A ∧ schur A ≤ energy A := by
  refine ⟨?_,(minimal (down_up A)).trans (upper A)⟩
  obtain ⟨a,ha,he⟩ := attained A
  have hl := lower a
  rw [ha,(equality ha).mpr he] at hl
  linarith only [hl]

end ChargeLimit.Whitney
