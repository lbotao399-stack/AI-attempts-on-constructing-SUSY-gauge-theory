import WickJets.Displacement

/-! Recover the dimension-independent variation of the vector argument from the held displacements. Only positive derivatives are needed. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open Filter Topology
variable {ι E : Type} [Fintype ι] [DecidableEq ι] {chart : Set (ι → ℝ)}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {g R D : ℝ}

theorem divide_real {f : E → ℝ} {k : ℕ} {w : E} {B : ℝ}
    (df : ContDiff ℝ K f) (hg : 0 < g) (hk : k ≤ K)
    (bound : ‖iteratedFDeriv ℝ k f w‖ ≤ g * B) :
    ‖iteratedFDeriv ℝ k (fun x => f x / g) w‖ ≤ B := by
  let L : ℝ →L[ℝ] ℝ := g⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have e : (fun x => f x / g) = L ∘ f := by
    funext x
    simp [L,div_eq_mul_inv,mul_comm]
  have norm : ‖L‖ ≤ g⁻¹ := by
    refine L.opNorm_le_bound (by positivity) fun y => ?_
    simp [L,abs_of_pos hg]
  rw [e]
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  exact (L.norm_iteratedFDeriv_comp_left df.contDiffAt hn).trans
    ((mul_le_mul norm bound (norm_nonneg _) (inv_nonneg.mpr hg.le)).trans_eq
      (inv_mul_cancel_left₀ hg.ne' _))

variable (Z : Displacement chart K u g R D) (hg : 0 < g) (hr : 0 ≤ R) (hd : 0 ≤ D)

include hg hr hd in
theorem Displacement.control_at (a : E)
    (ha : ∀ z i, i ∈ Z.held → ∀ k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (Z.offset z i) a‖ ≤ g * (R * D^k)) :
    ∀ z k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (Z.argument z) a‖ ≤ R * D^k := by
  intro z k pos hk
  have coord (i : ι) : ‖iteratedFDeriv ℝ k (fun w => Z.argument z w i) a‖ ≤ R * D^k := by
    by_cases h : i ∈ Z.held
    · simp only [Displacement.argument,if_pos h]
      exact divide_real (Z.smooth z i h) hg hk (ha z i h k pos hk)
    · simp only [Displacement.argument,if_neg h,iteratedFDeriv_const_of_ne (by omega : k ≠ 0),
        Pi.zero_apply,norm_zero]
      positivity
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have eq : iteratedFDeriv ℝ k (fun w => Z.argument z w i) a v =
      iteratedFDeriv ℝ k (Z.argument z) a v i := by
    rw [show (fun w => Z.argument z w i) = L ∘ Z.argument z from rfl,
      L.iteratedFDeriv_comp_left (Z.diff z).contDiffAt hn]
    rfl
  rw [← eq]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (coord i) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

include hg hr hd in
theorem Displacement.control :
    ∀ᶠ a in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (Z.argument z) a‖ ≤ R * D^k := by
  exact Z.velocity.mono (fun a ha => Z.control_at hg hr hd a ha)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.divide_real
#print axioms XuGap.WickJets.Displacement.control_at
#print axioms XuGap.WickJets.Displacement.control
