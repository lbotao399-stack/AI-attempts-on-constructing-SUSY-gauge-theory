import KernelJets.Score
import Mathlib.Analysis.ODE.Gronwall

/-! Along each segment the relative bound at all points implies a bound for absolute growth from the centre. No change of Gaussian law is involved. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology Metric
variable {r : ℝ} {f : E → ℂ}

theorem absolute {w : E} (hn : f w ≠ 0) (df : ContDiff ℝ K f)
    (p : priced K w D 1 (fun a => f a / f w)) (hd : 0 ≤ D) (k : ℕ) (hk : k ≤ K) :
    ‖iteratedFDeriv ℝ k f w‖ ≤ D^k * ‖f w‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have h := (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k
    (fun a => f a / f w) w) v).trans
    (mul_le_mul_of_nonneg_right (p.2 k hk) (Finset.prod_nonneg fun i _ => norm_nonneg _))
  rw [relative_derivative w df k hk, norm_div, mul_one, div_le_iff₀ (norm_pos_iff.mpr hn)] at h
  exact h.trans_eq (by ring)

theorem travel {w : E} (df : Differentiable ℝ f) (hw : w ∈ ball u r)
    (slope : ∀ x ∈ ball u r, ‖fderiv ℝ f x‖ ≤ D*‖f x‖) :
    ‖f w‖ ≤ ‖f u‖ * Real.exp (D * ‖w-u‖) := by
  let h : ℝ → E := fun t => u + t • (w-u)
  have dh (t : ℝ) : HasDerivAt h (w-u) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (w-u)).const_add u)
  have mem (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : h t ∈ ball u r := by
    rw [mem_ball,dist_eq_norm] at hw ⊢
    unfold h
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hw
  have line (t : ℝ) : HasDerivAt (f ∘ h) (fderiv ℝ f (h t) (w-u)) t :=
    (df (h t)).hasFDerivAt.comp_hasDerivAt t (dh t)
  have q := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f ∘ h) (f' := fun t => fderiv ℝ f (h t) (w-u))
    (a := 0) (b := 1) (δ := ‖f u‖) (K := D * ‖w-u‖) (ε := 0)
    (fun t _ => (line t).continuousAt.continuousWithinAt)
    (fun t _ => (line t).hasDerivWithinAt) (by simp [h])
    (fun t ht => ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (slope _ (mem t ht)) (norm_nonneg _))).trans_eq
        (by simp only [Function.comp_apply]; ring)) 1 ⟨zero_le_one,le_rfl⟩
  simpa [gronwallBound_ε0,h] using q

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.absolute
#print axioms XuGap.KernelJets.travel
