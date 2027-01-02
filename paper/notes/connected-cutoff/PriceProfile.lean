import PriceProduct

/-! # The unlogged cutoff multiplier on arbitrary plaquettes -/
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson ConnectedCutoff
open scoped ContDiff Matrix.Norms.L2Operator
noncomputable section

theorem price_profile {w : SU2 → ℝ} (hw : IsCutoff w) (d : ℝ) :
    ∃ (r : ℝ → ℝ) (M : ℝ), Continuous r ∧ 0 ≤ M ∧
       (∀ g : SU.group.El, |r (SU.group.chord g ^ 2)| ≤ Real.exp M) ∧
       ∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1 := by
  obtain ⟨k,hk,h⟩ := hw.smooth
  let r := fun s : ℝ => Real.exp (d/2*s) * k (2-s) / w 1
  have hr : Continuous r := by
    have hc := hk.continuous
    unfold r
    fun_prop
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hr.comp (SU.group.continuous_chord.pow 2)).continuousOn
  refine ⟨r,|C|,hr,abs_nonneg _,fun g => ?_,fun g => ?_⟩
  · have h' : |r (SU.group.chord g ^ 2)| ≤ C :=
      (Real.norm_eq_abs _).symm.trans_le (hC g (Set.mem_univ g))
    exact h'.trans ((le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)))
  unfold r
  rw [core_size,sub_sub_cancel,h g]

theorem price_profile_product {w : SU2 → ℝ} {r : ℝ → ℝ} {d : ℝ}
    (hr : ∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1)
    {N : ℕ+} (A : GaugeField N) (b : ℝ) :
    (∏ p : WilsonStartup.Cell N, coreSmooth (b-d) w (plaquette A p.1 p.2.val.1 p.2.val.2)) =
      Real.exp (-b * energy (portLinks A)) * ∏ p : WilsonStartup.Cell N,
        r (SU.group.chord (faceValue (portLinks A) p) ^ 2) := by
  rw [energy,Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [port_face,port_chord,hr,port_price,coreSmooth,← mul_div_assoc,← mul_assoc,← Real.exp_add,
    core_size]
  congr 3
  ring

end
end Paper.Occupied
