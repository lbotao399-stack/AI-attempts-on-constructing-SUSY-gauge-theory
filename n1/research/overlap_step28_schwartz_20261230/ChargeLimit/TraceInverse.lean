import ChargeLimit.TraceJacobi
import ChargeLimit.TraceDeriv

/-! Differentiate the inverse on the open set where the determinant is nonzero. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open Matrix
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {H G : ℝ → Matrix I I ℝ}
  {A B : Matrix I I ℝ} {t : ℝ}

omit [Fintype I] in
lemma Has.updated (h : Has H A t) (j : I) (v : I → ℝ) :
    Has (fun s => (H s).updateRow j v) (A.updateRow j 0) t := by
  intro i k
  by_cases he : i = j
  · subst i
    simp only [updateRow_self,Pi.zero_apply]
    exact hasDerivAt_const _ _
  simp only [updateRow_ne he]
  exact h i k

lemma Has.inv_exists (h : Has H A t) (hn : (H t).det ≠ 0) :
    Has (fun s => (H s)⁻¹) (speed (fun s => (H s)⁻¹) t) t := by
  intro i j
  suffices hd : DifferentiableAt ℝ (fun s => (H s)⁻¹ i j) t from hd.hasDerivAt
  simp only [inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  exact (h.det.differentiableAt.inv hn).mul (h.updated j (Pi.single i 1)).det.differentiableAt

lemma Has.inv (h : Has H A t) (hn : (H t).det ≠ 0) :
    Has (fun s => (H s)⁻¹) (-((H t)⁻¹ * A * (H t)⁻¹)) t := by
  have he : (fun s => (H s)⁻¹ * H s) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [h.det.continuousAt.eventually_ne hn] with s hs
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs)
  have hh := h.inv_exists hn
  have hu := (hh.mul h).unique ((Has.constant _ _).congr he)
  have hv := congrArg (fun M => M * (H t)⁻¹) hu
  simp only [add_mul,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one,zero_mul] at hv
  rw [mul_assoc,← eq_neg_of_add_eq_zero_left hv]
  exact hh

end ChargeLimit.LogDet
