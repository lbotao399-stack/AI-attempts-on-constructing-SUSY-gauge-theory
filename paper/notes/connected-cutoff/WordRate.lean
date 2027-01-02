import WordComparison
import WordMass
import MassRadius

/-! # Power-uniform comparison for reflected tests on a common law -/
namespace Paper.Reflection
open Occupied MeasureTheory
noncomputable section
variable {N : ℕ+} {ι : Type*} (cut : Lattice N)
    (s : Finset ι) (l : ι → List (Component N)) (c : ι → C(GaugeField (N*2), ℂ))
    (b : Bool) {k a d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hk : ∀ i ∈ s, (l i).length ≤ k)
    (hc : ∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^a)

include hk hc in
theorem wordPair_cost {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (U : GaugeField (N*2)) :
    ∑ i ∈ s, ‖c i U‖ * ((Real.sqrt m)⁻¹)^(l i).length ≤ A * (N.val:ℝ)^(a+d*k) := by
  have hn : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hr : (Real.sqrt m)⁻¹ ≤ (N.val:ℝ)^d :=
    (inv_anti₀ hm (Real.le_sqrt_of_sq_le (by nlinarith : m^2 ≤ m))).trans hd
  rw [pow_add,← mul_assoc,pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc U) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) hr _).trans (pow_le_pow_right₀ (one_le_pow₀ hn) (hk i hi))

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) (h0 : 0 < massPartition cut μ 0)
    (hn : 6 ≤ N.val)
    (hz : ∀ z : ℂ, ‖z‖ < ((N.val:ℝ)^d)⁻¹ →
      (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0)
include hA hk hc h h0 hn hz

theorem wordPair_rate (r : ℕ) :
    let p := 2 * (a+(d+5)*k) + r
    ((p+(d+5)+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ) →
    heatError N p * (2*Real.exp 1*(N.val:ℝ)^p) ≤ 1 →
    (N.val:ℝ)^r * ‖heatMoment cut μ (wordPair cut s l c b) / heatMoment cut μ (fun _ => 1) -
      baseMoment cut μ (wordPair cut s l c b) / baseMoment cut μ (fun _ => 1)‖ ≤
      heatError N p * (2*(A*A)*Real.exp 1*(1+Real.exp 1)*(N.val:ℝ)^p) := by
  intro p hp hs
  let m := ((N.val:ℝ)^(d+5))⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hm1 : m ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast N.pos))
  have hd : m⁻¹ ≤ (N.val:ℝ)^(d+5) := by simp [m]
  let B := (A*A)*(N.val:ℝ)^(2*(a+(d+5)*k))
  have hB : 0 ≤ B := by unfold B; positivity
  have hM : 0 ≤ massPartition cut μ m := integral_nonneg fun _ => norm_nonneg _
  have hv : massPartition cut μ m / massPartition cut μ 0 ≤ Real.exp 1 * (N.val:ℝ)^0 := by
    rw [pow_zero,mul_one]
    exact mass_ratio_of_power_disk cut h h0 hn hz
  obtain ⟨he,hq⟩ := rate_arithmetic (a:=2*(a+(d+5)*k)) (d:=0) (s:=r)
    hM h0 (by positivity : 0 ≤ A*A) (Real.exp_pos 1).le (show B ≤ _ from le_rfl) hv hs
  refine le_trans (mul_le_mul_of_nonneg_left (mark_heat_quotient cut (wordPair cut s l c b)
    hm hm1 hB ?_ p (d+5) hd hp h h0 (wordPair_tame cut s l c b) he) (by positivity)) hq
  intro U f M hM' hf
  refine (wordPair_bound cut s l c b U f hf).trans (mul_le_mul_of_nonneg_right ?_ hM')
  have hw := wordPair_cost s l c hk hc hm hm1 hd
  refine (mul_le_mul (hw (mirrorFineLinks U)) (hw U)
    (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans_eq ?_
  unfold B
  rw [two_mul,pow_add]
  ring

end
end Paper.Reflection
