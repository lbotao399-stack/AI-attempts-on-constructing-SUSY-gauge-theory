import MinorRates

/-! # Simultaneous replacement of the kernel and trace at a single heat time

The finite gauge measure includes any retained local trace term. Only
the comparison estimate uses m. Both insertions use a massless kernel.
The estimate is uniform in the sites and allows general joint tests. -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection Filter
open scoped Topology
noncomputable section
variable {k : ℕ} (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)

include hn in
private theorem error_times_power (p : ℕ) (K : ℝ) (hk : 0 ≤ K) :
    Tendsto (fun j => heatError (n j) p * (K * ((n j).val:ℝ)^p)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (polynomial_tilt_limit n hn p K)
  · exact Eventually.of_forall fun j => mul_nonneg (sub_nonneg.mpr
      (Real.one_le_exp (by positivity))) (by positivity)
  refine Eventually.of_forall fun j => mul_le_mul_of_nonneg_right
    (sub_le_sub (Real.exp_le_exp.mpr ?_) le_rfl) (by positivity)
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

variable (cut : ∀ j, Lattice (n j)) (μ : ∀ j, Measure (GaugeField (n j * 2)))
variable [∀ j, IsFiniteMeasure (μ j)] (m : ℕ → ℝ) (l : Fin k → Field)
variable (Z : ℕ → Matrix Field Field ℂ)
variable {b c d : ℕ} {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
variable (h : ∀ᶠ j in atTop, ∀ᵐ U ∂μ j, Regular (fermionLinks U))
variable (h0 : ∀ᶠ j in atTop, 0 < massPartition (cut j) (μ j) 0)
variable (hm : ∀ᶠ j in atTop, 0 < m j ∧ m j ≤ 1 ∧ (m j)⁻¹ ≤ ((n j).val:ℝ)^b)
variable (hz : ∀ᶠ j in atTop, ∀ i, (∑ a, ‖Z j (l i) a‖) ≤ A * ((n j).val:ℝ)^c)
variable (hv : ∀ᶠ j in atTop, massPartition (cut j) (μ j) (m j) /
    massPartition (cut j) (μ j) 0 ≤ C * ((n j).val:ℝ)^d)
include hn ha hc h h0 hm hz hv

theorem heat_uniform (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, heatMoment (cut j) (μ j) (fun _ => 1) ≠ 0 ∧
      ∀ x : Fin k → Lattice (n j),
        ((n j).val:ℝ)^s * columnError (cut j) (μ j) x l (Z j) < ε := by
  let p := (b+c)*k+d+d+s
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hp := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop ((p+b+9:ℕ):ℝ))
  have hs := (error_times_power n hn p (2*C) (by positivity)).eventually
    (gt_mem_nhds zero_lt_one)
  have he := (error_times_power n hn p (2*(12*A)^k*C*(1+C)) (by positivity)).eventually
    (gt_mem_nhds hε)
  filter_upwards [h,h0,hm,hz,hv,hp,hs,he] with j hj h₀ hjm hjz hjv hjp hjs hje
  obtain ⟨ne,err⟩ := heat_rate (s:=s) (cut j) hj h₀ hjm.1 hjm.2.1 l (Z j)
    ha hc hjm.2.2 hjz hjv hjp (le_of_lt hjs)
  exact ⟨ne,fun x => (err x).trans_lt hje⟩

/-- The weights may include the physical lattice spacing, the joint
position test, and a further polynomial rescaling. -/
theorem heat_joint_limit (g : ∀ j, (Fin k → Lattice (n j)) → ℂ)
    {s : ℕ} {D : ℝ} (hd : 0 < D)
    (hg : ∀ᶠ j in atTop, (∑ x, ‖g j x‖) ≤ D * ((n j).val:ℝ)^s) :
    Tendsto (fun j => ∑ x : Fin k → Lattice (n j), g j x *
      (heatMoment (cut j) (μ j) (column x l (Z j)) / heatMoment (cut j) (μ j) (fun _ => 1) -
       baseMoment (cut j) (μ j) (column x l (Z j)) / baseMoment (cut j) (μ j) (fun _ => 1)))
       atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := heat_uniform n hn cut μ m l Z ha hc h h0 hm hz hv s
    (by positivity : 0 < ε / (2*D))
  filter_upwards [hg,hu] with j hj hj'
  have hn' : 0 < ((n j).val:ℝ) := by exact_mod_cast (n j).pos
  have hp : 0 < ((n j).val:ℝ)^s := by positivity
  rw [dist_zero_right]
  refine (norm_sum_le _ _).trans_lt ?_
  let K := (ε / (2*D)) / ((n j).val:ℝ)^s
  have hK : 0 ≤ K := by unfold K; positivity
  refine lt_of_le_of_lt (b:=(∑ x, ‖g j x‖) * K) ?_ ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact (hj'.2 x).le)) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right hj hK).trans_lt ?_
  unfold K
  rw [show D * ((n j).val:ℝ)^s * (ε / (2*D) / ((n j).val:ℝ)^s) = ε/2 by field_simp]
  exact half_lt_self hε

end
end Paper.Occupied
