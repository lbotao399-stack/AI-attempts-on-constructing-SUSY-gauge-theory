import OsSpaceClaim

/-!
# Space translations and positive-time shifts of Euclidean words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

def tangent : Submodule ℝ E4 where
  carrier := {x | x 0 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y h k
    change x 0 = 0 at h
    change y 0 = 0 at k
    change x 0 + y 0 = 0
    rw [h,k,add_zero]
  smul_mem' := by
    intro c x h
    change x 0 = 0 at h
    change c * x 0 = 0
    rw [h,mul_zero]

def time (s : ℝ) : E4 := EuclideanSpace.single 0 s

variable {L : Type} {R : Alphabet L}

structure Motion (R : Alphabet L) where
  move : E4 → L → L
  zero (a : L) : move 0 a = a
  add (x y : E4) (a : L) : move x (move y a) = move (x+y) a
  rows (x : E4) (a : L) : R.rows (move x a) = R.rows a
  foot (x : E4) (a : L) : R.foot (move x a) = (fun y => x+y) '' R.foot a
  admits (x : E4) (w : List L) : R.admitted w → R.admitted (w.map (move x))
  mirror_time (t : ℝ) (a : L) : R.flip (move (time t) a) = move (time (-t)) (R.flip a)
  mirror_space (x : tangent) (a : L) : R.flip (move x a) = move x (R.flip a)

def translate (M : Motion R) (x : E4) (w : List L) := w.map (M.move x)

/-- Each shifted word uses the very same ordered labels with translated supports. -/
def Moved (M : Motion R) (A : tangent → Word R → Word R)
    (B : ℝ≥0 → Word R → Word R) : Prop :=
  (∀ x w, (A x w).val = translate M x w.val) ∧
  (∀ t w, (B t w).val = translate M (time t) w.val)

structure Regular (M : Motion R) (h : List L → ℂ) : Prop where
  invariant (x : E4) (w : List L) : h (translate M x w) = h w
  continuous_space (u v : Word R) :
    Continuous (fun x : tangent => h (reflected R u.val ++ translate M x v.val))
  continuous_time (u v : Word R) :
    Continuous (fun t : ℝ≥0 => h (reflected R u.val ++ translate M (time t) v.val))
  bounded_pair (u v : Word R) : ∃ C : ℝ, ∀ t : ℝ≥0,
    ‖h (reflected R u.val ++ translate M (time t) v.val)‖ ≤ C

def Acts (M : Motion R) (S : Space (Word R)) : Prop :=
  letI := S.normed
  letI := S.inner
  letI := S.complete
  ∃ (A : tangent → Word R → Word R) (B : ℝ≥0 → Word R → Word R)
    (U : tangent → S.H ≃ₗᵢ[ℂ] S.H) (P : ℝ≥0 → S.H →L[ℂ] S.H),
  Moved M A B ∧
  (∀ x w, U x (vector S w) = vector S (A x w)) ∧
  (∀ t w, P t (vector S w) = vector S (B t w)) ∧
  (∀ z, U 0 z = z) ∧ (∀ x y z, U (x+y) z = U x (U y z)) ∧
  (∀ z, P 0 z = z) ∧ (∀ t s z, P (t+s) z = P t (P s z)) ∧
  (∀ x t z, U x (P t z) = P t (U x z)) ∧
  (∀ t, ‖P t‖ ≤ 1 ∧ (P t).adjoint = P t ∧ ∀ z,
    (⟪z,P t z⟫_ℂ).im = 0 ∧ 0 ≤ (⟪z,P t z⟫_ℂ).re) ∧
  (∀ z, Continuous (fun x => U x z) ∧ Continuous (fun t => P t z)) ∧
  (∀ x, U x (vector S (empty R)) = vector S (empty R)) ∧
  (∀ t, P t (vector S (empty R)) = vector S (empty R))

def MotionClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D →
    ∀ M : Motion R, Regular M D.four →
    ∃ S, Realizes (kernel R D.four) S ∧ Vacuum R S ∧ Acts M S

#print axioms OsReflection.tangent
#print axioms OsReflection.time
#print axioms OsReflection.Motion
#print axioms OsReflection.translate
#print axioms OsReflection.Moved
#print axioms OsReflection.Regular
#print axioms OsReflection.Acts
#print axioms OsReflection.MotionClaim
end OsReflection
