import ChargeLimit.DiskJetPhysical

/-! Jacobi's formula for a real path of complex matrices, including its complex phase. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {H : ℝ → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {t : ℝ}

lemma entry (h : HasDerivAt H A t) (i j : I) :
    HasDerivAt (fun s => H s i j) (A i j) t :=
  (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma column (A B : Matrix I I ℂ) (i : I) (σ : Equiv.Perm I) :
    (∏ j, A.updateCol i (fun k => B k i) (σ j) j) =
    (∏ j ∈ Finset.univ.erase i, A (σ j) j) * B (σ i) i := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => updateCol_ne (Finset.mem_erase.mp hj).1

lemma replacement (A B : Matrix I I ℂ) :
    ∑ i, (A.updateCol i (fun k => B k i)).det = (A.adjugate * B).trace := by
  rw [trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cramer_apply,cramer_eq_adjugate_mulVec]
  rfl

lemma det_deriv (h : HasDerivAt H A t) :
    HasDerivAt (fun s => (H s).det) (((H t).adjugate * A).trace) t := by
  have hp (σ : Equiv.Perm I) :
      HasDerivAt (fun s => ∏ i, H s (σ i) i)
        (∑ i, ∏ j, ((H t).updateCol i (fun k => A k i)) (σ j) j) t := by
    simp_rw [column]
    simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd
      (u:=Finset.univ) (f:=fun i s => H s (σ i) i) (f':=fun i => A (σ i) i)
      (fun i _ => entry h (σ i) i)
  rw [← replacement]
  simp_rw [det_apply']
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun σ _ => (hp σ).const_mul _)

lemma tr_deriv (h : HasDerivAt H A t) :
    HasDerivAt (fun s => (H s).trace) A.trace t :=
  HasDerivAt.fun_sum (fun i _ => entry h i i)

end ChargeLimit.Screening
