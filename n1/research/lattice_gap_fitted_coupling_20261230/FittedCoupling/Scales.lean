import FittedCoupling.Boxes
import FittedCoupling.Placements
import XuGap.ActualU03SuperlogDelay948

/-!
# From the two local norm costs to one original correction constant

Use the distinct arguments x and y = x + ℓ in the output threshold
and the incoming inverse square root. The same constants can then be
used at every depth, period and level.
-/

noncomputable section

open Set
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03SuperlogDelay948

namespace FittedCoupling

def threshold (x : ℝ) : ℝ := scaleS x / Real.sqrt x

def weight (x ℓ : ℝ) : ℝ := threshold x / Real.sqrt (x + ℓ)

def unitCost (x ℓ : ℝ) : ℝ := weight x ℓ / threshold x ^ 2

theorem scale_identity {x ℓ : ℝ} (hx : 0 < x) (hl : 0 < ℓ) :
    unitCost x ℓ = (Real.sqrt x / Real.sqrt (x + ℓ)) / scaleS x := by
  have hS : 0 < scaleS x := Real.exp_pos _
  unfold unitCost weight threshold
  field_simp
  linear_combination -(Real.sqrt (x+ℓ) * scaleS x ^ 2) * Real.sq_sqrt hx.le

theorem cost_range {x ℓ : ℝ} (hx : 0 < x) (hl : 0 < ℓ) :
    0 ≤ unitCost x ℓ ∧ unitCost x ℓ ≤ 1 / scaleS x := by
  rw [scale_identity hx hl]
  have hS : 0 < scaleS x := Real.exp_pos _
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hS.le⟩
  exact (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt (by linarith))

/-- Constants may depend on the fixed block and letter parameters.
No index of a box, cutoff or step occurs in them. -/
structure Costs where
  H : ℝ
  G : ℝ
  κ₀ : ℝ
  short : 0 ≤ H
  gauge : 0 ≤ G
  pos : 0 < κ₀

def Costs.C (u : Costs) : ℝ := u.H + u.G / u.κ₀

theorem cost_nonneg (u : Costs) : 0 ≤ u.C :=
  add_nonneg u.short (div_nonneg u.gauge u.pos.le)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    {D : Set A}

/-- The two separate estimates of the two reset sections, before the sign and
division by the response of the unit action have been applied. -/
structure AtScale (u : Costs) (R : Readings A D) (x ℓ : ℝ) : Prop where
  short : R.short.cap ≤ u.H * unitCost x ℓ
  gauge : R.gauge.cap ≤ u.G * unitCost x ℓ
  floor : u.κ₀ ≤ R.floor

theorem scale_price {x ℓ : ℝ} (hx : 0 < x) (hl : 0 < ℓ)
    {u : Costs} {R : Readings A D} (h : AtScale u R x ℓ) :
    R.price ≤ correction u.C x := by
  have hu := cost_range hx hl
  calc
    _ ≤ u.H * unitCost x ℓ + (u.G * unitCost x ℓ) / u.κ₀ := by
      apply add_le_add h.short
      exact (div_le_div_of_nonneg_right h.gauge R.pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg u.gauge hu.1) u.pos h.floor)
    _ = u.C * unitCost x ℓ := by unfold Costs.C; ring
    _ ≤ u.C * (1 / scaleS x) := mul_le_mul_of_nonneg_left hu.2 (cost_nonneg u)
    _ = correction u.C x := by rw [correction, ← mul_div_assoc, mul_one]

/-- One sufficient source of the two estimates. The second operator is
the composition with short removal, using the same pre-reset array. -/
theorem paired_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [StarAddMonoid V] [StarModule ℂ V] (p : Placements V) (L : Labels A V D)
    (u : Costs) (x ℓ : ℝ)
    (hH : ‖p.H‖ * L.cap ≤ u.H * unitCost x ℓ)
    (hG : ‖p.post‖ * L.cap ≤ u.G * unitCost x ℓ)
    (hk : u.κ₀ ≤ p.floor) : AtScale u (paired p L) x ℓ :=
  ⟨hH, hG, hk⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] {c : Trial n} {r : Fin (n+1) → ℝ}

/-- The output is the unmodified C/S budget of the fitted trajectory. -/
def fromLocalCosts (B : LocalArrays E c r) (u : Costs) {x ℓ : ℝ} (hx : 0 < x) (hl : 0 < ℓ)
    (h : ∀ j : Fin n, AtScale u (B.read j) (x + j.val * ℓ) ℓ) :
    Schedule E c r (fun j => correction u.C (x + j * ℓ)) where
  toLocalArrays := B
  budget j := scale_price (by positivity) hl (h j)

end FittedCoupling

#print axioms FittedCoupling.scale_identity
#print axioms FittedCoupling.cost_range
#print axioms FittedCoupling.cost_nonneg
#print axioms FittedCoupling.scale_price
#print axioms FittedCoupling.paired_scale
