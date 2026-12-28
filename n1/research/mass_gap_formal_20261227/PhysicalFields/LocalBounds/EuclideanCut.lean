import LocalBounds.EuclideanJet
/-! Fixed smooth cutoff at unit scale, and an explicit shrinking
sequence. The chosen norm on the two coordinate pairs is the
product norm. The rotation argument only uses a flat interior
and compact support, with no radial integration formula. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euBump : ContDiffBump (0 : Z) := ⟨1,2,by norm_num,by norm_num⟩

def Compose.euCutoff : euTest :=
  ⟨fun z => (euBump z : ℂ),show ContDiff ℝ ∞ _ from
    Complex.ofRealCLM.contDiff.comp (euBump.contDiff (n:=⊤))⟩

theorem Compose.eu_cutoff_one {z : Z} (h : ‖z‖ ≤ 1) : euCutoff.val z = 1 := by
  change (euBump z : ℂ) = 1
  rw [euBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact h),
    Complex.ofReal_one]

theorem Compose.eu_cutoff_zero {z : Z} (h : 2 ≤ ‖z‖) : euCutoff.val z = 0 := by
  change (euBump z : ℂ) = 0
  rw [euBump.zero_of_le_dist (by rw [dist_zero_right]; exact h),Complex.ofReal_zero]

theorem Compose.eu_cutoff_deriv (v : Z) : euD v euCutoff ∈ euAnnulus := by
  intro x hx
  have near : ∃ c : ℂ, euCutoff.val =ᶠ[𝓝 x] fun _ => c := by
    rcases hx with h|h
    · refine ⟨1,?_⟩
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds h)] with y hy
      exact eu_cutoff_one (le_of_lt hy)
    · refine ⟨0,?_⟩
      filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds h)] with y hy
      exact eu_cutoff_zero (le_of_lt hy)
  obtain ⟨c,hc⟩ := near
  rw [eu_derivative,hc.fderiv_eq,fderiv_const_apply]
  rfl

def Compose.euRadius (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem Compose.eu_radius_pos (n : ℕ) : 0 < euRadius n :=
  pow_pos (by norm_num : (0:ℝ) < 1/2) n

theorem Compose.eu_radius_limit : Tendsto euRadius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

def Compose.euAt (n : ℕ) (f : euTest) (z : Z) := f.val ((euRadius n)⁻¹ • z)

theorem Compose.eu_support {f : euTest} (h : f ∈ euAnnulus)
    {n : ℕ} {z : Z} (hz : euAt n f z ≠ 0) :
    euRadius n ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * euRadius n := by
  have p := eu_radius_pos n
  have norm : ‖(euRadius n)⁻¹ • z‖ = ‖z‖ / euRadius n := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),div_eq_inv_mul]
  have ne : ¬(‖(euRadius n)⁻¹ • z‖ < 1 ∨ 2 < ‖(euRadius n)⁻¹ • z‖) :=
    fun a => hz (h _ a)
  rw [norm,not_or,not_lt,not_lt,le_div_iff₀ p,div_le_iff₀ p,one_mul] at ne
  exact ne

theorem Compose.eu_shrink {U : Set Z} (hU : U ∈ 𝓝 (0:Z)) :
    ∀ᶠ n in atTop, ∀ f ∈ euAnnulus, Function.support (euAt n f) ⊆ U \ {0} := by
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [eu_radius_limit.eventually (gt_mem_nhds (half_pos hr))] with n hn
  intro f hf z hz
  obtain ⟨a,c⟩ := eu_support hf hz
  refine ⟨b ?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    linarith
  · exact norm_pos_iff.mp ((eu_radius_pos n).trans_le a)

#print axioms XuGap.Compose.eu_cutoff_one
#print axioms XuGap.Compose.eu_cutoff_zero
#print axioms XuGap.Compose.eu_cutoff_deriv
#print axioms XuGap.Compose.eu_radius_pos
#print axioms XuGap.Compose.eu_radius_limit
#print axioms XuGap.Compose.eu_support
#print axioms XuGap.Compose.eu_shrink
end XuGap
