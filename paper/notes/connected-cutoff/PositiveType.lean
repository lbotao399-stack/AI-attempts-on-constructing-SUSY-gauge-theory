import Paper.Target
import Mathlib.Topology.LocallyConstant.Basic

/-! A flat auxiliary cutoff on SU(2) cannot itself serve as the positive-type
factor η of the paper. Three real coefficients already detect the failure. -/
namespace Paper.ConnectedCutoff
open Matrix Complex Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section

private def turn (a : ℝ) : SU2 :=
  ⟨!![(Real.cos a : ℂ), (Real.sin a : ℂ); -(Real.sin a : ℂ), (Real.cos a : ℂ)], by
    have e : (Real.sin a : ℂ)^2 + (Real.cos a : ℂ)^2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq a
    rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_cos,-Complex.ofReal_sin,Matrix.mul_apply,Fin.sum_univ_two,star_apply] <;> ring_nf <;>
        first | exact e | linear_combination e
    · rw [det_fin_two]
      simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
      linear_combination e⟩

private lemma turn_continuous : Continuous turn := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private lemma turn_zero : turn 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn]

private lemma turn_pi : (turn Real.pi).val = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn]

/-- This condition is necessary for positive type, already on real tests.
No regularity of the function is used. -/
theorem no_flat_positive {c : SU2 → ℝ} (hc : IsCutoff c) {δ : ℝ}
    (hd : 0 < δ) (flat : ∀ g : SU2, ‖g.val - 1‖ ≤ δ → c g = 1) :
    ∃ (g : Fin 3 → SU2) (v : Fin 3 → ℝ),
      (∑ i, ∑ j, v i * v j * c ((g i)⁻¹ * g j)) < 0 := by
  by_contra! h
  have h1 : c 1 = 1 := flat 1 (by simpa using hd.le)
  have eq (g k : SU2) (a : c (g⁻¹ * k) = 1) (b : c (k⁻¹ * g) = 1) :
      c g + c g⁻¹ = c k + c k⁻¹ := by
    let t := ((c k + c k⁻¹) - (c g + c g⁻¹)) / 2
    have hh := h ![1,g,k] ![t,1,-1]
    simp [Fin.sum_univ_three,h1,a,b] at hh
    dsimp [t] at hh
    nlinarith [sq_nonneg (c g + c g⁻¹ - (c k + c k⁻¹))]
  have loc : IsLocallyConstant (fun x => c (turn x) + c (turn x)⁻¹) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ca : Continuous fun y => ‖((turn y)⁻¹ * turn x).val - 1‖ :=
      ((continuous_subtype_val.comp (turn_continuous.inv.mul continuous_const)).sub continuous_const).norm
    have cb : Continuous fun y => ‖((turn x)⁻¹ * turn y).val - 1‖ :=
      ((continuous_subtype_val.comp (continuous_const.mul turn_continuous)).sub continuous_const).norm
    filter_upwards [ca.continuousAt.eventually (gt_mem_nhds (by simpa using hd)),
      cb.continuousAt.eventually (gt_mem_nhds (by simpa using hd))] with y ha hb
    exact eq _ _ (flat _ ha.le) (flat _ hb.le)
  have he := loc.apply_eq_of_preconnectedSpace 0 Real.pi
  have ht : (turn Real.pi)⁻¹ = turn Real.pi := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (turn Real.pi).val * (turn Real.pi).val = 1
    rw [turn_pi,neg_mul_neg,one_mul]
  have hz : c (turn Real.pi) = 0 := by
    by_contra hn
    have hs := hc.small _ hn
    rw [turn_pi,show (-(1:Matrix (Fin 2) (Fin 2) ℂ)) - 1 = -(2:ℝ) • (1:Matrix (Fin 2) (Fin 2) ℂ) by
      rw [neg_smul,two_smul]; abel, norm_smul,norm_neg,norm_one] at hs
    norm_num at hs
  simp [turn_zero,ht,hz,h1] at he

end
end Paper.ConnectedCutoff
