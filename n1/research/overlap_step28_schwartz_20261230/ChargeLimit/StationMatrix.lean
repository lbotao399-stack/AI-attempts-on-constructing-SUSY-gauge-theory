import ChargeLimit.StationEnvelope

/-! The complete, unprojected Hessian also has a uniform maximum-norm bound and propagation radius one. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

def matrixOf (f : Field N → ℝ) (X : Field N) : Field N →L[ℝ] Field N :=
  LinearMap.toContinuousLinearMap {
    toFun Y := coords (hessian f X Y)
    map_add' Y Z := by rw [map_add]; rfl
    map_smul' t Y := by rw [map_smul,RingHom.id_apply]; rfl }

lemma entry_eq (f : Field N → ℝ) (X Y : Field N) (i : Index N) :
    matrixOf f X Y i = hessian f X Y (unit i) := rfl

lemma matrix_near (h : Ready c s X) {i : Index N} (e : ∀ j, Near 1 i j → Y j = Z j) :
    matrixOf (action c s) X Y i = matrixOf (action c s) X Z i := by
  rw [entry_eq,entry_eq,h.second,h.second]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hv : visits p i.1
  · rw [show here p Y = here p Z from depend hv e]
  rw [Chart.outside p hv,map_zero,map_zero]

lemma matrix_sq (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    sq (matrixOf (action c s) X Y) ≤ L.C^2 * sq Y := by
  apply L.dual hs hx
  rw [← inner_self]
  exact eval (hessian (action c s) X Y) _

theorem matrix_norm (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    ‖matrixOf (action c s) X Y‖ ≤ count 1 * L.C * ‖Y‖ := by
  let M := matrixOf (action c s) X
  have h (A B : Field N) : sq (M A - M B) ≤ L.C^2 * sq (A-B) := by
    rw [← map_sub]
    exact L.matrix_sq hs hx _
  have he : ‖M Y - M 0‖ ≤ count 1 * L.C * ‖Y-(0:Field N)‖ := by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg (count_pos _).le L.C_pos.le) (norm_nonneg _))).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact localized (f:=M) L.C_pos.le i 1 Y 0 (h _ _)
      (matrix_near (L.ready hs hx) (fun _ k => splice_eq k Y 0))
  rw [map_zero,sub_zero,sub_zero] at he
  exact he

end Bounds

end ChargeLimit.Chart
