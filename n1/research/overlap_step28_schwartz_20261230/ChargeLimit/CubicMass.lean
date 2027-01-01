import ChargeLimit.CubicSize

/-! Absorption of the small chart error yields a total mass bound even for a signed perturbation parameter. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

namespace Modulus
variable {L : Bounds c} (P : Modulus L) {A : Tree.Links N}

open Coordinates (seed_mass seed_fiber)

def width := min P.radius (1/(6144*P.K))

lemma width_pos : 0 < P.width := lt_min P.pos (by have := P.large; positivity)

lemma within (hr : r ≤ P.width) : r ≤ L.radius :=
  ((hr.trans (min_le_left _ _)).trans P.le)

lemma loss (hr : r ≤ P.width) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) :
    -(sq X / 1024) ≤ action c s X - action c s (0:Field N) := by
  have he := (abs_le.mp (P.expand (hr.trans (min_le_left _ _)) hs hx)).1
  have hh : r ≤ 1/(6144*P.K) := hr.trans (min_le_right _ _)
  rw [le_div_iff₀ (mul_pos (by norm_num) P.large)] at hh
  linarith only [he,mul_le_mul_of_nonneg_right hh (nonneg X),kinetic_pos (links X)]

lemma size (hr : r ≤ P.width) (hs : |s| ≤ r) (ha : ‖A‖ ≤ L.margin)
    (hx : ‖L.lift s A‖ ≤ r) : sq (L.lift s A) ≤ budget L * Forest.mass A := by
  have hy : ‖seed N A‖ ≤ L.radius :=
    (seed_le A).trans (ha.trans (by linarith [L.margin_le,L.pos]))
  have hu := hs.trans (P.within hr)
  have he := L.least hu ha hy (seed_fiber A)
  have hl := P.loss hr hs hx
  have hg := L.growth hu hy
  rw [← seed_mass,budget]
  linarith only [diff (seed N A) (L.lift s A),he,hl,hg]

end Modulus

end Bounds

end ChargeLimit.Chart
