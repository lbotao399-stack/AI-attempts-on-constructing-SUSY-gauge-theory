import OsClaim

/-!
# The null quotient, the completed Hilbert space and the vacuum class
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L W : Type}

def form (K : W → W → ℂ) (u v : W →₀ ℂ) : ℂ :=
  u.sum fun i a => v.sum fun j b => conj a * (b * K i j)

def atom (w : W) : W →₀ ℂ := Finsupp.single w 1

structure Space (W : Type) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  read : (W →₀ ℂ) →ₗ[ℂ] H
  dense : DenseRange read

def vector (S : Space W) (w : W) : S.H := S.read (atom w)

def Realizes (K : W → W → ℂ) (S : Space W) : Prop :=
  letI := S.normed
  letI := S.inner
  (∀ u v, ⟪S.read u,S.read v⟫_ℂ = form K u v) ∧
  (∀ a b, ⟪vector S a,vector S b⟫_ℂ = K a b) ∧
  (∀ u, S.read u = 0 ↔ form K u u = 0) ∧
  (∃ N : Submodule ℂ (W →₀ ℂ), (∀ u, u ∈ N ↔ form K u u = 0) ∧
    ∃ j : ((W →₀ ℂ) ⧸ N) ≃ₗ[ℂ] LinearMap.range S.read,
      ∀ u, (j (Submodule.Quotient.mk u) : S.H) = S.read u) ∧
  Dense ((Submodule.span ℂ (Set.range (vector S))) : Set S.H)

def Vacuum (R : Alphabet L) (S : Space (Word R)) : Prop :=
  letI := S.normed
  letI := S.inner
  ‖vector S (empty R)‖ = 1 ∧ Nontrivial S.H ∧
  ∀ a b : Word R, count R a.val % 2 ≠ count R b.val % 2 →
    ⟪vector S a,vector S b⟫_ℂ = 0

def SpaceClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) {h : List L → ℂ}, Ordered R h → Positive (kernel R h) →
    ∃ S, Realizes (kernel R h) S ∧ Vacuum R S

def ReconstructionClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D →
    ∃ S, Realizes (kernel R D.four) S ∧ Vacuum R S

#print axioms OsReflection.form
#print axioms OsReflection.atom
#print axioms OsReflection.Space
#print axioms OsReflection.vector
#print axioms OsReflection.Realizes
#print axioms OsReflection.Vacuum
#print axioms OsReflection.SpaceClaim
#print axioms OsReflection.ReconstructionClaim
end OsReflection
