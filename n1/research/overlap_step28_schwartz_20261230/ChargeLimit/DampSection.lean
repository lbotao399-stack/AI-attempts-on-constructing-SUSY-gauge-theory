import ChargeLimit.DampTail

/-! The stationary fine field is a uniformly Lipschitz section of the actual two-link product. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {A B : Tree.Links N}

def lift (s : ℝ) (A : Tree.Links N) := L.actual s (seed N A)

lemma lift_le (hs : |s| ≤ L.radius) (ha : ‖A‖ ≤ L.margin) :
    ‖L.lift s A‖ ≤ L.radius :=
  L.actual_le hs ((seed_le _).trans ha)

lemma lift_small (hs : |s| ≤ L.radius) (ha : ‖A‖ ≤ L.margin) :
    ‖L.lift s A‖ ≤ (1+L.K) * ‖A‖ :=
  (L.actual_small hs ((seed_le _).trans ha)).trans
    (mul_le_mul_of_nonneg_left (seed_le _) (add_nonneg zero_le_one L.K_pos.le))

lemma section_lipschitz (hs : |s| ≤ L.radius) (ha : ‖A‖ ≤ L.margin) (hb : ‖B‖ ≤ L.margin) :
    ‖L.lift s A - L.lift s B‖ ≤ (1+L.K) * ‖A-B‖ := by
  have h := L.actual_stable hs ((seed_le _).trans ha) ((seed_le _).trans hb)
  rw [← map_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_left (seed_le _) (add_nonneg zero_le_one L.K_pos.le))

lemma fiber (hs : |s| ≤ L.radius) (ha : ‖A‖ ≤ L.margin) : Fiber A (L.lift s A) :=
  Fiber.add _ (L.solve_free hs (L.room ((seed_le _).trans ha)))

theorem critical (hs : |s| ≤ L.radius) (ha : ‖A‖ ≤ L.margin) :
    grad c s (L.lift s A) = 0 := L.euler hs ((seed_le _).trans ha)

theorem least (hs : |s| ≤ L.radius) (ha : ‖A‖ ≤ L.margin)
    (hx : ‖X‖ ≤ L.radius) (hf : Fiber A X) :
    action c s (L.lift s A) + sq (X - L.lift s A) / 256 ≤ action c s X :=
  L.minimum hs hx (L.lift_le hs ha) (hf.sub (L.fiber hs ha)) (L.critical hs ha)

theorem greatest (hb : 0 < β) (hs : |4/β| ≤ L.radius) (ha : ‖A‖ ≤ L.margin)
    (hx : ‖X‖ ≤ L.radius) (hf : Fiber A X) :
    Real.log (wilsonWeight β c (field X)) + β * sq (X-L.lift (4/β) A) / 1024 ≤
      Real.log (wilsonWeight β c (field (L.lift (4/β) A))) :=
  L.maximum hb hs (L.lift_le hs ha) hx (L.fiber hs ha) hf (L.critical hs ha)

theorem only (hs : |s| ≤ L.radius) (ha : ‖A‖ ≤ L.margin)
    (hx : ‖X‖ ≤ L.radius) (hf : Fiber A X) (hg : grad c s X = 0) :
    X = L.lift s A :=
  L.unique hs hx (L.lift_le hs ha) (hf.sub (L.fiber hs ha)) (hg.trans (L.critical hs ha).symm)

end Bounds

end ChargeLimit.Chart
