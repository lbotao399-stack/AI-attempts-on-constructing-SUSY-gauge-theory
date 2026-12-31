import TargetShortDistance.Tensor

/-! A product approximate identity on the actual four-dimensional support windows. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ}

def sample (p : ℕ) (z : Fin m → Space) (K : (Fin m → Space) → ℂ) : ℂ :=
  ∫ x, (density p z x : ℂ) * K x

def Near (z : Fin m → Space) (K : (Fin m → Space) → ℂ) : Prop :=
  ContinuousOn K (Metric.closedBall z (1/4))

variable {K : (Fin m → Space) → ℂ} {z : Fin m → Space}

theorem Near.integrable (h : Near z K) (p : ℕ) :
    Integrable (fun x => (density p z x : ℂ) * K x) := by
  have a : Continuous fun x => (density p z x : ℂ) :=
    Complex.continuous_ofReal.comp (density_cont p z)
  apply (ContinuousOn.integrableOn_compact (isCompact_closedBall z (1/4))
    (a.continuousOn.mul h)).integrable_of_forall_notMem_eq_zero
  intro x hx
  have e : density p z x = 0 :=
    by_contra fun e => hx ((density_support p z e).trans (width_le p))
  change (density p z x : ℂ) * K x = 0
  rw [e,Complex.ofReal_zero,zero_mul]

theorem sample_const (z : Fin m → Space) (p : ℕ) (a : ℂ) :
    sample p z (fun _ => a) = a := by
  rw [sample, integral_mul_const, integral_complex_ofReal,mass,Complex.ofReal_one,one_mul]

theorem Near.approx (h : Near z K) {ε : ℝ} (p : ℕ)
    (e : ∀ x, dist x z ≤ width p → ‖K x - K z‖ ≤ ε) :
    ‖sample p z K - K z‖ ≤ ε := by
  have hs : Near z (fun _ => K z) := continuousOn_const
  have eq : sample p z K - K z = ∫ x, (density p z x : ℂ) * (K x - K z) := by
    simp_rw [mul_sub]
    rw [integral_sub (h.integrable p) (hs.integrable p)]
    exact congrArg (sample p z K - ·) (sample_const z p (K z)).symm
  rw [eq]
  have hi := (density_integrable p z).mul_const ε
  have ht : ∫ x, density p z x * ε = ε := by rw [integral_mul_const,mass,one_mul]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)).trans ht.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (positive p z x)]
  by_cases hn : density p z x = 0
  · simp only [hn,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (e x (density_support p z hn)) (positive p z x)

theorem Near.limit (h : Near z K) :
    Tendsto (fun p => sample p z K) atTop (𝓝 (K z)) := by
  have hc : ContinuousAt K z := h.continuousAt (Metric.closedBall_mem_nhds z (by norm_num))
  rw [Metric.tendsto_nhds]
  intro ε hp
  obtain ⟨d,hd,b⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hp)
  filter_upwards [width_zero.eventually (gt_mem_nhds hd)] with p h'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (h.approx p ?_) (half_lt_self hp)
  intro x hx
  rw [← dist_eq_norm]
  exact (b (hx.trans_lt h')).le

end
end TargetReconstruction.ShortTest
