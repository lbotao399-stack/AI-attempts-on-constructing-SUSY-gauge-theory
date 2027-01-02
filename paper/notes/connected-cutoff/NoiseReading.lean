import OrbitDominated
import KernelDensity

/-! # Scalar pullback as the normalized mixture of link noise readings

The prediction and its likelihood are those in the actual gauge step.
Normalization follows by integrating the density of the given kernel.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Cube YM.CF.SU YM.CF.Skye YM.CF.Scree
noncomputable section

variable {N M : Side} (T : RG.StepData (More N) (More M)) (β : ℝ)
    (hp : T.IsKernel β SU.group)

include hp in
theorem kernel_likelihood_sum (U : Pane M) : ∑ t, T.likelihood U t = 1 := by
  have hu := hp.total U
  unfold RG.StepData.density at hu
  rw [integral_finsetSum _] at hu
  · simpa only [integral_const_mul,T.noise_mass,mul_one] using hu
  intro t _
  exact (T.noise_integrable β (T.prediction U t)).const_mul _

theorem noise_smul_integrable {g : Orbit N → ℂ} (hg : Integrable g (city N)) (Q : Pane N) :
    Integrable (fun s : Orbit N => T.noise β Q s.1 • g s) (city N) := by
  have hj : Integrable (fun s : Orbit N => T.noise β Q s.1) (city N) :=
    (T.noise_integrable β Q).comp_fst _
  refine hg.bdd_smul (Real.exp (|β * T.kernel.penalty| * 2 * Fintype.card (Edge (Site (More N)))))
    hj.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  have h := noise_bounds T (β:=β) le_rfl (gauge_price_bound SU.group) Q s.1
  exact (Real.norm_of_nonneg ((Real.exp_pos _).le.trans h.1)).le.trans h.2

theorem scalarPull_noise_eq {g : Orbit N → ℂ} (hg : Integrable g (city N)) (u : Orbit M) :
    scalarPull T β g u = ∑ t, T.likelihood u.1 t •
      ∫ s : Orbit N, T.noise β (T.prediction u.1 t) s.1 • g s ∂city N := by
  unfold scalarPull RG.StepData.density
  simp_rw [Finset.sum_smul,mul_smul]
  rw [integral_finsetSum _]
  · exact Finset.sum_congr rfl fun _ _ => integral_smul _ _
  intro t _
  exact (noise_smul_integrable T β hg (T.prediction u.1 t)).smul (T.likelihood u.1 t)

include hp

theorem scalarPull_noise_le_of_integrable {g : Orbit N → ℂ} (hg : Integrable g (city N))
    {ε : ℝ} (h : ∀ Q : Pane N, ‖∫ s : Orbit N, T.noise β Q s.1 • g s ∂city N‖ ≤ ε)
    (u : Orbit M) : ‖scalarPull T β g u‖ ≤ ε := by
  rw [scalarPull_noise_eq T β hg u]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ t, T.likelihood u.1 t * ε) ?_ ?_)
  · refine Finset.sum_le_sum fun t _ => ?_
    rw [norm_smul,Real.norm_of_nonneg (T.likelihood_pos _ _)]
    exact mul_le_mul_of_nonneg_left (h (T.prediction u.1 t)) (T.likelihood_pos _ _)
  · rw [← Finset.sum_mul,kernel_likelihood_sum T β hp,one_mul]

theorem scalarPull_noise_le (f : GaugeField (N*2) → ℂ) (hf : Measurable f)
    {r : ℝ} (hr : ∀ U, ‖f U‖ ≤ r)
    {ε : ℝ} (h : ∀ Q : Pane N,
      ‖∫ s : Orbit N, T.noise β Q s.1 • (f ∘ readLinks) s ∂city N‖ ≤ ε)
    (u : Orbit M) : ‖scalarPull T β (f ∘ readLinks) u‖ ≤ ε := by
  have hi : Integrable (f ∘ readLinks) (city N) :=
    Integrable.of_bound (hf.comp (read_links_preserve N).measurable).aestronglyMeasurable
      r (ae_of_all _ fun s => hr (readLinks s))
  exact scalarPull_noise_le_of_integrable T β hp hi h u

end
end Paper.Occupied
