import OsComplete
import OsQuotient
import OsHermitian

/-!
# Hilbert realization of a finite-family positive kernel
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W : Type} {K : W → W → ℂ}

theorem realizes_of (S : Space W)
    (a : letI := S.normed
         letI := S.inner
         ∀ u v, ⟪S.read u,S.read v⟫_ℂ = form K u v) : Realizes K S := by
  letI := S.normed
  letI := S.inner
  refine ⟨a,?_,?_,algebraic S.read (form K) a,total S.read S.dense⟩
  · intro u v
    exact (a (atom u) (atom v)).trans (on_atoms K u v)
  · intro u
    rw [← a,inner_self_eq_zero]

theorem realize (p : Positive K) : ∃ S, Realizes K S := by
  apply complete_form (core p)
  intro H n i c q d a
  let S : Space W := ⟨H,q,d⟩
  have e (u v) : ⟪q u,q v⟫_ℂ = form K u v := a u v
  exact ⟨S,realizes_of S e⟩

#print axioms OsReflection.realizes_of
#print axioms OsReflection.realize
end OsReflection
