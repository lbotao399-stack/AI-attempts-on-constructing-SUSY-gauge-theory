import ChargeCoreAll

/-! # Unit spatial cells for the vacuum anticommutator -/
set_option autoImplicit false
namespace Paper
open Filter
open scoped Topology SchwartzMap ContDiff
noncomputable section

abbrev Tile := Fin 3 → ℤ

def tilePoint (i : Tile) (j : Fin 3) : ℝ := i j

def tileSite (i : Tile) : Space :=
  WithLp.toLp 2 (Fin.snoc (tilePoint i) 0 : Fin 4 → ℝ)

def tileBox (n : ℕ) : Finset Tile :=
  Finset.Icc (fun _ => -(n:ℤ)) (fun _ => (n:ℤ))

def tileWeight (b : (Fin 3 → ℝ) → ℝ) (R : ℕ) (i : Tile) : ℝ :=
  b (((R:ℝ)+1)⁻¹ • tilePoint i)

local notation "Test" => 𝓢(Space,ℂ)

def tileBase {t : ℝ → ℝ} {φ : (Fin 3 → ℝ) → ℝ}
    (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)
    (hφ : HasCompactSupport φ) (hφφ : ContDiff ℝ ∞ φ) : Test :=
  chargeSequenceOf ht hφ htt hφφ 0

def tileReal (f : Test) : Prop := ∀ x, f x = star (f x)

structure VacuumForm (B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ) : Prop where
  nonneg : ∀ f, 0 ≤ B f f
  symm : ∀ f g, B f g = B g f
  move : ∀ (a : Space) f g, B (chargeShift a f) (chargeShift a g) = B f g
  local_ : ∀ f g, tileReal f → tileReal g →
    (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) → B f g = 0
  cont : Continuous (fun p : Test × Test => B p.1 p.2)

structure TilePartition (φ : (Fin 3 → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  small : tsupport φ ⊆ Metric.closedBall (0:Fin 3 → ℝ) 2
  covering : ∀ S : Finset Tile, ∀ x : Fin 3 → ℝ,
    (∀ i : Tile, ‖x-tilePoint i‖ ≤ 2 → i ∈ S) → (∑ i ∈ S, φ (x-tilePoint i)) = 1

namespace TilePartition

theorem compact {φ : (Fin 3 → ℝ) → ℝ} (h : TilePartition φ) :
    HasCompactSupport φ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.small

end TilePartition

/-- The errors are given in the frame of each cell. M bounds the
time coordinate of the common base and of every error. -/
structure TileExpansion (P : Test) (h : ℕ → Test) (b : (Fin 3 → ℝ) → ℝ)
    (L M : ℕ) (e : ℕ → Tile → Test) : Prop where
  positive : 1 ≤ L
  baseReal : tileReal P
  baseSupport : ∀ x ∈ tsupport P, |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2
  real : ∀ R : ℕ, ∀ i ∈ tileBox (L*(R+1)), tileReal (e R i)
  support : ∀ R : ℕ, ∀ i ∈ tileBox (L*(R+1)), ∀ x ∈ tsupport (e R i),
    |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2
  bound : ∀ k m : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ i ∈ tileBox (L*(R+1)),
    ((R:ℝ)+1) * SchwartzMap.seminorm ℂ k m (e R i) ≤ C
  sum : ∀ R, h R = ∑ i ∈ tileBox (L*(R+1)),
    chargeShift (tileSite i) (tileWeight b R i • P + e R i)
  pad : ∀ R i, tileWeight b R i ≠ 0 →
    ∀ j ∈ tileBox (2*M+4), i+j ∈ tileBox (L*(R+1))

end
end Paper
