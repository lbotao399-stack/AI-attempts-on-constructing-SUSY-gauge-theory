import GnNull
import GnProduct

/-!
# The cyclic representation associated to any normalized positive polynomial state
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}

theorem unit_vector {φ : localPoly T →ₗ[ℂ] ℂ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : localPoly T →ₗ[ℂ] H}
    (s : Seed T) (h : State T φ) (k : ∀ A B, ⟪q A,q B⟫_ℂ = ker s φ A B)
    (J : localPoly T) (j : J.val = 1) :
    ‖q J‖ = 1 ∧ ∀ A : localPoly T, ⟪q J,q A⟫_ℂ = φ A := by
  have a : Adj T J J := by
    intro v w
    rw [j,Module.End.one_apply,Module.End.one_apply]
  have l (A : localPoly T) : ⟪q J,q A⟫_ℂ = φ A :=
    SectorGNS.matrix s k a (by rw [j,one_mul])
  refine ⟨?_,l⟩
  have y : ‖q J‖^2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),l,h.1 J j,RCLike.one_re]
  nlinarith [norm_nonneg (q J)]

theorem cyclic_of {φ : localPoly T →ₗ[ℂ] ℂ}
    (s : Seed T) (h : State T φ) (Q : Fiber T)
    (k : ∀ A B, pair Q A B = ker s φ A B)
    (u : letI := Q.normed
         letI := Q.inner
         ∀ A B, Q.act A (Q.read.rangeRestrict B) = Q.read.rangeRestrict (times A B)) :
    Cyclic T φ Q := by
  letI := Q.normed
  letI := Q.inner
  have r : ∀ A B, ⟪Q.read A,Q.read B⟫_ℂ = ker s φ A B := k
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A D B Y a e
    exact SectorGNS.matrix s r a e
  · intro A D Y a e
    rw [← SectorGNS.matrix s r a e,inner_self_eq_zero]
  · intro A B Y e
    have y : Y = times A B := Subtype.ext e
    refine ⟨?_,product u e,?_⟩
    · rw [y]
      exact u A B
    · rw [y]
      exact null_left s r A B
  · intro A D a v w
    exact inner_act s r u a v w
  · intro J j
    obtain ⟨l,t⟩ := unit_vector s h r J j
    obtain ⟨m,v⟩ := unit_action u j
    exact ⟨l,m,fun A => ⟨v A,t A⟩⟩

theorem bundle {φ : localPoly T →ₗ[ℂ] ℂ} (s : Seed T) (h : State T φ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : localPoly T →ₗ[ℂ] H) (d : DenseRange q)
    (k : ∀ A B, ⟪q A,q B⟫_ℂ = ker s φ A B) : ∃ Q, Cyclic T φ Q := by
  obtain ⟨π,u⟩ := SectorGNS.descend q (null_left s k)
  let Q : Fiber T := ⟨H,q,d,π⟩
  exact ⟨Q,cyclic_of s h Q k u⟩

theorem gram_inner {φ : localPoly T →ₗ[ℂ] ℂ} (s : Seed T) (h : State T φ)
    (A B : localPoly T) : (gram s h).inner A B = ker s φ A B := rfl

theorem cyclic_from_form {φ : localPoly T →ₗ[ℂ] ℂ} (s : Seed T) (h : State T φ)
    (e : PreInnerProductSpace.Core ℂ (localPoly T))
    (em : ∀ A B, e.inner A B = ker s φ A B) : ∃ Q, Cyclic T φ Q :=
  complete_form e fun H _ _ _ q d r => bundle s h H q d fun a b => (r a b).trans (em a b)

theorem cyclic : CyclicClaim :=
  fun s _ h => cyclic_from_form s h (gram s h) (gram_inner s h)

#print axioms SectorGNS.unit_vector
#print axioms SectorGNS.cyclic_of
#print axioms SectorGNS.bundle
#print axioms SectorGNS.gram_inner
#print axioms SectorGNS.cyclic_from_form
#print axioms SectorGNS.cyclic
end SectorGNS
