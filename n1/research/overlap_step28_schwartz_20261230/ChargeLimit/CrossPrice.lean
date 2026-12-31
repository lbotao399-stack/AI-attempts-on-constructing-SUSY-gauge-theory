import ChargeLimit.CrossLink
import ChargeLimit.CrossSpin
import ChargeLimit.CrossWords
import ChargeLimit.MassOptimal

/-! Explicit costs of both rows after division by the massless
vacuum. The comparison mass is t² throughout. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

open Center (undo convertRaw delta append removed extra ext slots)
variable {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open Tail (ray ordinaryCost derivativeCost)
variable {m : ℕ}

def linkCost (α : Fin 4) (k : ℕ) (t : ℝ) :=
  linkFactor α * (2*k*t⁻¹ + 2*(k:ℝ)^2*t)

def spinCost (α : Fin 4) (k : ℕ) (β t : ℝ) :=
  spinFactor α * |β| * (2*k*t)

def loss (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (t : ℝ) (m : ℕ) := ray m * MassBound.offer N β κ Z l t

lemma linkCost_nonneg (α : Fin 4) (k : ℕ) (ht : 0 < t) : 0 ≤ linkCost α k t := by
  have := linkFactor_nonneg α
  unfold linkCost
  positivity

lemma spinCost_nonneg (α : Fin 4) (k : ℕ) (β : ℝ) (ht : 0 < t) :
    0 ≤ spinCost α k β t := by
  have := spinFactor_nonneg α
  unfold spinCost
  positivity

lemma loss_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (ht : t ∈ Set.Ioc (0:ℝ) 1) (m : ℕ) :
    0 ≤ loss N β κ Z l t m :=
  mul_nonneg (Tail.ray_pos _).le (MassBound.offer_nonneg _ _ hc _ _ ht)

lemma reduce_price (k : ℕ) (b : ℝ) (ht : 0 < t) :
    reduced t⁻¹ (hit k t) b * t⁻¹ = (2*k*t⁻¹ + 2*(k:ℝ)^2*t)*b := by
  unfold reduced hit
  field_simp

end ChargeLimit.Cross
