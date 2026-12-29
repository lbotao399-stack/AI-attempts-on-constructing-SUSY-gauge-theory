import XuGap.OriginalU05AdaptiveCalibration851
open Filter Topology
namespace XuGap
theorem originalU05ShrinkCell851 (n₀ ν η : ℝ) 
    (hη : 0 < η) :
    ∃ k : ℕ, (ν+1)*(n₀*((1/2:ℝ)*(1/3:ℝ)^k))^4 ≤ η := by
  have hlim : Tendsto (fun k : ℕ => (1/3:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh := (tendsto_const_nhds (x := (ν+1)*n₀^4*(1/2:ℝ)^4)).mul (hlim.pow 4)
  have hh' : Tendsto (fun k : ℕ => ((ν+1)*n₀^4*(1/2:ℝ)^4)*((1/3:ℝ)^k)^4) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 4 ≠ 0), mul_zero] using hh
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hh'.eventually (eventually_lt_nhds hη))
  refine ⟨k,?_⟩
  calc
    (ν+1)*(n₀*((1/2:ℝ)*(1/3:ℝ)^k))^4 =
      ((ν+1)*n₀^4*(1/2:ℝ)^4)*((1/3:ℝ)^k)^4 := by ring
    _ ≤ η := (hk k le_rfl).le
#print axioms originalU05ShrinkCell851
end XuGap
