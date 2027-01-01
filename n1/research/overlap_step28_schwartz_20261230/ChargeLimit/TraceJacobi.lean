import ChargeLimit.TraceColumn

/-! Jacobi's determinant formula from differentiating individual matrix entries. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open Matrix
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {H G : ℝ → Matrix I I ℝ}
  {A B : Matrix I I ℝ} {t : ℝ}

lemma Has.det (h : Has H A t) :
    HasDerivAt (fun s => (H s).det) (((H t).adjugate * A).trace) t := by
  have hp (σ : Equiv.Perm I) :
      HasDerivAt (fun s => ∏ i, H s (σ i) i)
        (∑ i, ∏ j, ((H t).updateCol i (fun k => A k i)) (σ j) j) t := by
    simp_rw [column]
    simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd
      (u:=Finset.univ) (f:=fun i s => H s (σ i) i) (f':=fun i => A (σ i) i)
      (fun i _ => h (σ i) i)
  rw [← replacement]
  simp_rw [det_apply']
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun σ _ => (hp σ).const_mul _)

lemma Has.log (h : Has H A t) (hn : (H t).det ≠ 0) :
    HasDerivAt (fun s => Real.log (H s).det) (((H t)⁻¹ * A).trace) t := by
  convert! h.det.log hn using 1
  rw [inv_def,Ring.inverse_eq_inv,smul_mul_assoc,trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

end ChargeLimit.LogDet
