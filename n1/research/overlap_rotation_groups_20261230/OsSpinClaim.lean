import OsSpinBase
import OsConeClaim

/-!
# A spatial spin action on finite Euclidean labels and on the reconstructed representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


structure Spatial {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℝ≥0 → H →L[ℂ] H) (U : E4 → H ≃ₗᵢ[ℂ] H) (W : rotations →* (H ≃ₗᵢ[ℂ] H)) : Prop where
  continuous (v : H) : Continuous (fun A => W A v)
  heat (A : rotations) (s : ℝ≥0) (v : H) : W A (P s v) = P s (W A v)
  covariant (A : rotations) (x : E4) (v : H) :
    W A (U x v) = U (lorentz A.val x) (W A v)

variable {L : Type} {R : Alphabet L}

structure SpinWords (M : Motion R) (h : List L → ℂ) where
  rotate : rotations →* Module.End ℂ (Word R →₀ ℂ)
  vacuum (A : rotations) : rotate A (atom (empty R)) = atom (empty R)
  pair (A : rotations) (u v : Word R) :
    form (kernel R h) (atom u) (rotate A (atom v)) =
    form (kernel R h) (rotate A⁻¹ (atom u)) (atom v)
  continuous (u v : Word R) :
    Continuous (fun A => form (kernel R h) (atom u) (rotate A (atom v)))
  shift (A : rotations) (x : E4) (F G : Word R → Word R) :
    (∀ w, (F w).val = translate M x w.val) →
    (∀ w, (G w).val = translate M (lorentz A.val x) w.val) →
    ∀ w, rotate A (atom (F w)) = Finsupp.lmapDomain ℂ ℂ G (rotate A (atom w))
  support (A : rotations) (w y : Word R) : y ∈ (rotate A (atom w)).support →
    ∀ a ∈ y.val, ∀ x ∈ R.foot a, ∃ b ∈ w.val, ∃ z ∈ R.foot b, x = lorentz A.val z
  turn (w : Word R) : rotate fullTurn (atom w) = ((-1:ℂ)^count R w.val) • atom w

def Spins {M : Motion R} {h : List L → ℂ} (k : SpinWords M h) (S : Space (Word R)) :
    letI := S.normed
    letI := S.inner
    (ℝ≥0 → S.H →L[ℂ] S.H) → (E4 → S.H ≃ₗᵢ[ℂ] S.H) →
      (rotations →* (S.H ≃ₗᵢ[ℂ] S.H)) → Prop :=
  letI := S.normed
  letI := S.inner
  fun P U W => Spatial P U W ∧
    (∀ A v, W A (S.read v) = S.read (k.rotate A v)) ∧
    (∀ A, W A (vector S (empty R)) = vector S (empty R)) ∧
    (∀ A c, ∀ v ∈ coneSpace S c, W A v ∈ coneSpace S c) ∧
    ∀ w : Word R, W fullTurn (vector S w) = ((-1:ℂ)^count R w.val) • vector S w

def SpinClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}
    {S : Space (Word R)} {P U}, Realizes (kernel R h) S → Represents M S P U →
      ∀ k : SpinWords M h, ∃ W, Spins k S P U W

def SpinBuildClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D → Stable R →
    ∀ M : Motion R, Regular M D.four → ∀ k : SpinWords M D.four,
    ∃ S, Realizes (kernel R D.four) S ∧ Vacuum R S ∧ Cyclic M S ∧
      ∃ P U W, Represents M S P U ∧ Spins k S P U W

#print axioms OsReflection.Spatial
#print axioms OsReflection.SpinWords
#print axioms OsReflection.Spins
#print axioms OsReflection.SpinClaim
#print axioms OsReflection.SpinBuildClaim
end OsReflection
