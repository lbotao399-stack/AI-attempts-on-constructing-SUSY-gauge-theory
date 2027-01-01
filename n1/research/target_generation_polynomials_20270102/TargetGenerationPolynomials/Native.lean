import TargetGenerationSeeds.Root

/-! The polynomial pair before the two ordered limits. It uses the genuine bare adjoint of the polynomial, the reflected fourth coordinate and the reversed first word on the right. -/

namespace TargetGenerationPolynomials
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences TargetGenerationSeeds
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)

open TargetBareTransport (words)
open TargetBareClover (mixtures)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {G : ℕ → Set Bare} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
def pair (u v : Word Bare) : Word Bare :=
  v ++ (u.map fun e => (maps.j e.1, mirrorT 3 e.2)).reverse

def matrix (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (z : SumOf Bare) (m n : ℕ) : ℂ :=
  ∑ i : Fin z.length, ∑ j : Fin z.length, conj (z.get i).1 * (z.get j).1 *
    bareValue (p m) (β m n) c (N m n) (mix m n) (pair (z.get i).2 (z.get j).2)

def probe (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ ψ : ℕ → ℕ) (z : SumOf Bare) (m n : ℕ) : ℝ :=
  (matrix p N c β mix z (ψ m) (φ n)).re

theorem pair_in_array (h : IsBare X mix ι) (u v : Word Bare) :
    words ι (pair u v) = rawPair X id (words ι u) (words ι v) := by
  have adj (x : Bare) : X.θ • ι x = ι (maps.j x) :=
    h.adjoint _ _ ((maps.reflected _ _).mpr rfl)
  simp [pair,words,rawPair,List.map_reverse,Function.comp_def,adj]

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.pair
#print axioms TargetGenerationPolynomials.matrix
#print axioms TargetGenerationPolynomials.probe
#print axioms TargetGenerationPolynomials.pair_in_array
