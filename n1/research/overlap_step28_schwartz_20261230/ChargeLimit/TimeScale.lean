import ChargeLimit.TimeSplit

/-! For window R=s^(n+N) and time step s^(-5), the far and
near errors have exactly the same power of s. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R : ℝ} {A : ℝ → ℝ → ℝ} {H : ℝ → ℝ}

lemma step_mem (hs : 1 ≤ s) : (s^5)⁻¹ ∈ Ioc (0:ℝ) 1 :=
  ⟨inv_pos.mpr (pow_pos (zero_lt_one.trans_le hs) _), inv_le_one_of_one_le₀ (one_le_pow₀ hs)⟩

lemma scaled_far (hs : 1 ≤ s) (ho : 3*N < 2*n) :
    L*(s^(n+N))^3*((s^5)⁻¹)^n = L / s^(2*n - 3*N) := by
  have h : 0 < s := by linarith
  rw [inv_pow,← pow_mul,← pow_mul,← div_eq_mul_inv,
    div_eq_div_iff (by positivity) (by positivity),mul_assoc,← pow_add]
  rw [show (n+N)*3+(2*n-3*N)=5*n by omega]

lemma scaled_near (hs : 1 ≤ s) (ho : 3*N < 2*n) :
    M*((s^5)⁻¹)⁻¹^N / (s^(n+N))^2 = M / s^(2*n - 3*N) := by
  have h : 0 < s := by linarith
  rw [inv_inv,← pow_mul,← pow_mul,div_eq_div_iff (by positivity) (by positivity),
    mul_assoc,← pow_add,show 5*N+(2*n-3*N)=(n+N)*2 by omega]

namespace Balance
variable (a : Balance n N A H L M)
include a

theorem scaled (hs : 1 ≤ s) (ht : (s^5)⁻¹ ≤ t) :
    A (s^(n+N)) t ≤ predict n ((s^5)⁻¹) H + (L + (2^n-1)*M) / s^(2*n-3*N) := by
  have he := a.bound (R:=s^(n+N)) (one_le_pow₀ hs) (step_mem hs) ht
  rwa [scaled_far hs a.order,scaled_near hs a.order,← mul_div_assoc,← add_div] at he

/-- Positivity of the local trace already follows from one-sided continuity. -/
theorem sign (hH : ContinuousWithinAt H (Ici 0) 0) : 0 ≤ H 0 := by
  have hu : Tendsto (fun s : ℝ => (s^5)⁻¹) atTop (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (by decide : 5 ≠ 0)), ?_⟩
    exact (eventually_ge_atTop (1:ℝ)).mono (fun _ hs => (step_mem hs).1.le)
  have hb := predict_trace hH hu a.order_pos
  have hn : 2*n - 3*N ≠ 0 := (Nat.sub_pos_of_lt a.order).ne'
  have he := hb.add (tendsto_const_nhds (x:=L + (2^n-1)*M) |>.div_atTop
    (tendsto_pow_atTop (α:=ℝ) hn))
  rw [add_zero] at he
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  exact ((a.positive _ (one_le_pow₀ hs)).nonneg zero_lt_one).trans
    (a.scaled hs (step_mem hs).2)

end Balance
end ChargeLimit.VacuumSign
