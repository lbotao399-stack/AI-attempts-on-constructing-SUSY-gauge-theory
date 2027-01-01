import ChargeLimit.CubicLinear

/-! The actual reduced Hessian is uniformly close to the flat Schur form in every direction. -/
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

lemma hessian_bound (hr : r ≤ P.width) (hs : |s| ≤ r) (ha : ‖A‖ < L.margin)
    (hh : (1+L.K) * ‖A‖ ≤ r) (B : Tree.Links N) :
    |diag (L.reduced s) A B - Tree.effective B / 2| ≤ P.error * r * Forest.mass B := by
  have hu := hs.trans (P.within hr)
  have hx := (L.lift_small hu ha.le).trans hh
  let Y := L.response hu (L.lift_le hu ha.le) (seed N B)
  let Z := encode (Forest.optimum N B)
  have hy : Fiber B Y := L.response_free _ _ _
  have e : diag (L.reduced s) A B = diag (action c s) (L.lift s A) Y := by
    rw [diag,L.reduced_schur hu ha,(L.lift_derivative hu ha).fderiv]
    rfl
  have hv : diag (action c s) (L.lift s A) Y + sq (Z-Y) / 128 ≤ diag (action c s) (L.lift s A) Z :=
    L.variational _ _ (optimum_mem B)
  have hp : 0 ≤ 6*P.K*r := mul_nonneg (mul_pos (by norm_num) P.large).le ((abs_nonneg s).trans hs)
  have h1 := (P.diagonal (hr.trans (min_le_left _ _)) hs hx Y).trans
    (mul_le_mul_of_nonneg_left (P.response_size hr hs hx B) hp)
  have h2 := (P.diagonal (hr.trans (min_le_left _ _)) hs hx Z).trans
    (mul_le_mul_of_nonneg_left (opt_bound L B) hp)
  rw [show Tree.kinetic (links Z) = Tree.effective B from Forest.optimum_energy B] at h2
  rw [e,error,abs_le]
  constructor
  · linarith only [(abs_le.mp h1).1,Tree.least hy.down]
  · linarith only [(abs_le.mp h2).2,hv,nonneg (Z-Y)]

end Modulus

end Bounds

end ChargeLimit.Chart
