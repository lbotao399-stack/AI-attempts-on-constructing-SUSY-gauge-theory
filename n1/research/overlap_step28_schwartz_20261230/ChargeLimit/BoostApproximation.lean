import ChargeLimit.BoostSmoothing

/-! Uniform horizontal-strip bounds and strong approximation at
rapidity zero. The scalar mass is √π, independent of the width. -/
noncomputable section
open Paper Filter MeasureTheory Complex
open scoped Real ComplexConjugate InnerProductSpace Topology
namespace ChargeLimit.Wedge
open Physical Ordered
variable {T : QuantumTheory} (W : SectorBase T)

theorem strip_bound {a : ℝ} (ha : a ≠ 0) (x : Vacua.Fixed W) (R : ℝ) :
    ∃ C : ℝ, ∀ u : ℂ, |u.im| ≤ R → ‖(gamma W a x u:T.H)‖ ≤ C := by
  refine ⟨∫ t, heatBound (|a| * R) t * ‖(x:T.H)‖,?_⟩
  intro u hu
  let v := (u.im:ℂ)*I
  have he : v + (u.re:ℂ) = u := by rw [add_comm]; exact re_add_im u
  have h : ‖(a:ℂ)*v‖ ≤ |a| * R := by
    simpa [norm_mul,v] using mul_le_mul_of_nonneg_left hu (abs_nonneg a)
  rw [← he,gamma_shift W ha,travel_norm,gamma_apply]
  refine norm_integral_le_of_norm_le ((bound_integrable _).mul_const _) ?_
  filter_upwards with t
  rw [source_norm]
  exact mul_le_mul_of_nonneg_right (heat_norm _ _ _ h) (norm_nonneg _)

lemma source_zero (a : ℝ) (x : Vacua.Fixed W) (t : ℝ) :
    source W a x 0 t = Real.exp (-1*t^2) • (travel W (t/a) x:T.H) := by
  rw [source,heat_zero,conj_ofReal,Complex.coe_smul]

theorem gamma_limit (x : Vacua.Fixed W) :
    Tendsto (fun n => (gamma W (node n)⁻¹ x 0:T.H)) atTop
      (𝓝 (Real.sqrt π • (x:T.H))) := by
  let g (t : ℝ) := Real.exp (-1*t^2)
  have he : (∫ t : ℝ, g t • (x:T.H)) = Real.sqrt π • (x:T.H) := by
    rw [integral_smul_const,show (∫ t : ℝ, g t) = Real.sqrt π by
      simpa only [div_one] using integral_gaussian 1]
  rw [← he]
  simp_rw [gamma_apply]
  refine tendsto_integral_of_dominated_convergence (fun t => g t * ‖(x:T.H)‖)
    (fun n => (source_integrable W _ _ _).aestronglyMeasurable)
    ((integrable_exp_neg_mul_sq zero_lt_one).mul_const _) ?_ ?_
  · intro n
    filter_upwards with t
    rw [source_zero,norm_smul,travel_norm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  filter_upwards with t
  simp_rw [source_zero,div_inv_eq_mul]
  have ht : Tendsto (fun n => t * node n) atTop (𝓝 0) := by
    simpa using (node_tendsto.mono_right nhdsWithin_le_nhds).const_mul t
  have hv := ((travel_continuous W x).tendsto 0).comp ht
  rw [travel_zero] at hv
  exact tendsto_const_nhds.smul hv

end ChargeLimit.Wedge
