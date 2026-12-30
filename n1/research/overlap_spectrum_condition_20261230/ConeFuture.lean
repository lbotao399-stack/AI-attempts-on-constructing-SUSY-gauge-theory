import ConeGram
import ConeIdentity
import ConePauli

/-!
# Every smooth momentum expectation is future causal
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

theorem future (h : Charges T) (v : T.U.smooth) : mean T v ∈ forwardCone := by
  let a : Fin 2 → T.H := fun i => (T.Qb i v : T.H)
  let b : Fin 2 → T.H := fun i => (T.Q i v : T.H)
  apply cone_of_pos _ _ h.a_pos
  have g : (T.a : ℂ) • mink (mean T v) = gram a + (gram b)ᵀ := by
    ext i j
    exact identity h v i j
  rw [g]
  exact (gram_pos a).add (gram_pos b).transpose

#print axioms SUSYCone.future
end SUSYCone
