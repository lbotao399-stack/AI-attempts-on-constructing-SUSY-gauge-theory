import ChargeLimit.CubicPinch

/-! Volume-independent unnormalized L² control of the actual derivative of the section. -/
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

lemma response_size (hr : r ≤ P.width) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) (B : Tree.Links N) :
    sq (L.response (hs.trans (P.within hr)) (hx.trans (P.within hr)) (seed N B)) ≤
      budget L * Forest.mass B := by
  let R := L.response (hs.trans (P.within hr)) (hx.trans (P.within hr)) (seed N B)
  have he : diag (action c s) X R + sq (seed N B - R)/128 ≤
      diag (action c s) X (seed N B) :=
    L.variational _ _ (seed_fiber B)
  have hg : diag (action c s) X (seed N B) ≤ L.C * sq (seed N B) := by
    unfold diag
    linarith only [L.upper (hs.trans (P.within hr)) (hx.trans (P.within hr)) (seed N B) (seed N B),
      le_abs_self (hessian (action c s) X (seed N B) (seed N B))]
  have hu := (abs_le.mp (P.diagonal (hr.trans (min_le_left _ _)) hs hx R)).1
  have hh : r ≤ 1/(6144*P.K) := hr.trans (min_le_right _ _)
  rw [le_div_iff₀ (mul_pos (by norm_num) P.large)] at hh
  have hl : -(sq R / 1024) ≤ diag (action c s) X R := by
    linarith only [hu,mul_le_mul_of_nonneg_right hh (nonneg R),kinetic_pos (links R)]
  rw [← seed_mass,budget]
  change sq R ≤ _
  linarith only [he,hg,hl,diff (seed N B) R,nonneg (seed N B - R)]

end Modulus

end Bounds

end ChargeLimit.Chart
