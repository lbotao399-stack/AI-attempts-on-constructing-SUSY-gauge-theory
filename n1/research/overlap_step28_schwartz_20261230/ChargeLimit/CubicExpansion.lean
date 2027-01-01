import ChargeLimit.CubicMean

/-! Uniform cubic error with total coordinate mass and supremum amplitude, including the inverse coupling. -/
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

theorem expand (hr : r ≤ P.radius) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) :
    |action c s X - action c s (0:Field N) - Tree.kinetic (links X)/4| ≤
      6*P.K*r * sq X := by
  let q := Tree.kinetic (links X)/4
  have h0 : ‖(0:Field N)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg X).trans hx
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖line 0 X t‖ ≤ r := by
    simpa only [sub_zero] using between hx h0 ht
  have hu := hr.trans P.le
  have hq (t : ℝ) : HasDerivAt (fun t : ℝ => t^2 * q) (2*t*q) t := by
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one] using
      ((hasDerivAt_pow 2 t).mul_const q)
  obtain ⟨t,ht,he⟩ := mvt (f:=fun t => action c s (line 0 X t) - t^2 * q)
    (g:=fun t => fderiv ℝ (action c s) (line 0 X t) X - 2*t*q)
    (fun t ht => (first (L.ready (hs.trans hu) ((h t ht).trans hu)).smooth).sub (hq t))
  obtain ⟨W,hw,hw'⟩ := P.slope_at hr hs (h t (Ioo_subset_Icc_self ht)) X
  rw [line,zero_add,map_smul,smul_apply,smul_eq_mul] at hw'
  rw [start,show line 0 X 1 = X by simp [line],one_pow,one_mul,zero_pow (by decide),
    zero_mul,sub_zero,line,zero_add,hw'] at he
  have he' : action c s X - action c s (0:Field N) - Tree.kinetic (links X)/4 =
      t * (diag (action c s) W X - Tree.kinetic (links X)/2) := by
    unfold q at he
    unfold diag
    linarith only [he]
  rw [he',abs_mul,abs_of_pos ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans (P.diagonal hr hs hw X)

end Modulus

end Bounds

end ChargeLimit.Chart
