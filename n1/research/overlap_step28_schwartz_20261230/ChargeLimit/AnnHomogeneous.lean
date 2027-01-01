import ChargeLimit.AnnFourth

/-! Homogeneity and a common Lipschitz bound on a fixed annulus. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

lemma homogeneous (i j : Fin 4) (x : Space) {s : ℝ} (hs : 0 < s) :
    lead i j x = s^4 * lead i j (s • x) := by
  by_cases hx : x = 0
  · simp [hx,lead,coord,mixed]
  have hn := norm_ne_zero_iff.mpr hx
  simp only [lead,coord,mixed,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    PiLp.smul_apply,smul_eq_mul]
  norm_num
  field_simp

lemma lead_smooth (i j : Fin 4) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (lead i j) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hnorm : ContDiffAt ℝ 1 (fun y : Space => ‖y‖) x := contDiffAt_id.norm ℝ hx
  unfold lead coord mixed
  fun_prop (disch := first | exact hx | positivity)

lemma lip (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ region 3, ∀ y ∈ region 3, |lead i j x - lead i j y| ≤ C * ‖x-y‖ := by
  have hh : LocallyLipschitzOn (region 3) (lead i j) := by
    intro x hx
    obtain ⟨K,T,hT,h⟩ := (lead_smooth i j (norm_ne_zero_iff.mp (nonzero hx))).exists_lipschitzOnWith
    exact ⟨K,T,mem_nhdsWithin_of_mem_nhds hT,h⟩
  obtain ⟨K,hK⟩ := hh.exists_lipschitzOnWith_of_compact (compact _)
  refine ⟨K,K.coe_nonneg,fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hK.dist_le_mul x hx y hy

end ChargeLimit.Annulus
