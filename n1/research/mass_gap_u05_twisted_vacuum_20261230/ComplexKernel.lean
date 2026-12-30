import TwistedVacuum.ComplexFlow

/-! Unprojected complex thermal matrix element with its initial vector and final mass insertion. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {J : Type} [Fintype J]
variable {Z : Type}

theorem kernel_pair (r : State Q) (H : Z → Mat Q) (v : J → Q → ℂ) (s : J → ℝ) (x y : Z)
    (ht : Matrix.trace (H y) = 0) (hh : star (H y) = H y) (A B : Carrier Q)
    (Y T : Super Q) (hy : ∀ X, Y X = A * X + X * Aᴴ) (hb : ∀ X, T X = B * X + X * Bᴴ)
    {u : ℝ} (hu : 0 ≤ u) (m : ℝ) :
    (evaluateAt r (exponential (m • T) *
      exponential (u • quantize (twoSides r) (packed (H x) (H y) s v)) *
      exponential Y)) =
    complexFlow (localDrift H u) (scatter v u) (fun _ => initialVector r A)
      (fun _ => exponential (m • B)) r (doubledSign s) x y := by
  change ((exponential (m • T)
    (exponential (u • quantize (twoSides r) (packed (H x) (H y) s v))
      (exponential Y (projectorAt r)))) r r) = _
  rw [initial_heat Y A r hy,scatter_heat hu r H v s x y ht hh,paired_action T B hb m]
  rfl

#print axioms TwistedVacuum.kernel_pair

end TwistedVacuum
end
