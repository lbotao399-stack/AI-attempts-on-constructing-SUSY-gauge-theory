import ChargeLimit.EuclideanEstimates

/-! The order of limits in the step 22 comparison. The scale limit
is only used at each fixed sufficiently large separation. No uniform
rate in T and no estimate on a diagonal sequence of T's is needed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical Tubes

def SeparatedSD (D : Data) (g : Test) : Prop :=
  ∃ (r : ℕ → ℝ) (c : ℂ) (K : ℝ → ℝ),
    (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝[>] 0) ∧ c ≠ 0 ∧
    Tendsto (fun n => pairAt D g 2 (r n)) atTop (𝓝 c) ∧
    (∀ᶠ T in atTop, Tendsto (fun n => (squareAt D g 2 (r n) (T * r n)).re) atTop (𝓝 (K T))) ∧
    Tendsto K atTop (𝓝 (‖c‖^2))

variable {g : Test} {D : Data}

lemma compact_gap (hg : HasCompactSupport (⇑g)) : ∀ᶠ T : ℝ in atTop, Gap T g := by
  obtain ⟨M,hM⟩ := hg.isCompact.exists_bound_of_continuousOn (f:=id) continuousOn_id
  filter_upwards [eventually_gt_atTop (2*M)] with T ht x hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((time_le x).trans (hM _ hx))) (by norm_num : (0:ℝ) ≤ 2)) ht

lemma Gap.scale {T r : ℝ} (h : Gap T g) (hr : 0 < r) :
    Gap (T * r) (dilate r g) := by
  intro x hx
  have he := mul_lt_mul_of_pos_right (h _ (scale_support hr hx)) hr
  rw [PiLp.smul_apply,smul_eq_mul,mul_assoc,mul_comm (r⁻¹ * x 3),
    mul_inv_cancel_left₀ hr.ne'] at he
  exact he

theorem SeparatedSD.estimates (h : SeparatedSD D g) (hg : HasCompactSupport (⇑g)) :
    EuclideanEstimates D g 2 := by
  obtain ⟨r,c,K,hp,hr,hc,h₂,h₄,hk⟩ := h
  refine ⟨r,c,hp,hr,hc,h₂,fun ε hε => ?_⟩
  obtain ⟨T,⟨ht,hs⟩,hu⟩ := ((h₄.and (compact_gap (reflect_compact hg))).and
    (hk.eventually (gt_mem_nhds (lt_add_of_pos_right (‖c‖^2) hε)))).exists
  filter_upwards [ht.eventually (gt_mem_nhds hu)] with n hn
  exact ⟨T * r n,hs.scale (hp n),le_of_lt hn⟩

end ChargeLimit.Ordered
