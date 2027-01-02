import TargetLocalNoise.Delay

/-! Cutoff choice precedes the period. The tail estimate holds simultaneously over all admissible lower scales. The shift has the sign of the actual running schedule. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {x y u : ℝ}
def waiting (n d : ℕ) := Real.exp (Real.exp (max 24 (2*(n:ℝ)+d)))

def nextScale (x L : ℝ) := x + 11 / (3*Real.pi^2) * Real.log L

theorem next_ge (x : ℝ) {L : ℝ} (hl : 1 ≤ L) : x ≤ nextScale x L :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg hl))

theorem ready {n d : ℕ} (h : waiting n d ≤ y) :
    1 ≤ Real.log y ∧ 24 ≤ Real.log (Real.log y) ∧
      2*(n:ℝ)+d ≤ Real.log (Real.log y) := by
  unfold waiting at h
  have h1 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h1
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  exact ⟨(Real.one_le_exp (le_max_of_le_left (by norm_num))).trans h1, max_le_iff.mp h2⟩

theorem simultaneous (n d : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ y →
      errorAt y * (1+(buffer x:ℝ))^n ≤ 2*3^n / (Real.log y)^d := by
  filter_upwards [eventually_ge_atTop (waiting n d)] with y hy
  obtain ⟨he,hu,hn⟩ := ready hy
  exact fun _ hx hxy => suppress hx hxy he hu n d hn

theorem zero_scaled {n d : ℕ} (x : ℝ → ℝ)
    (hx : ∀ᶠ y in atTop, 1 ≤ x y ∧ x y ≤ y) :
    Tendsto (fun y => errorAt y * (1+(buffer (x y):ℝ))^n * (Real.log y)^d)
      atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => 2*(3:ℝ)^n / Real.log y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_ge_atTop (waiting n (d+1)),hx] with y hy e
    obtain ⟨hl,hu,-⟩ := ready hy
    have hh := (error_bound (show 0 < y by linarith [e.1,e.2]) hl hu).1
    have hy' : 0 ≤ Real.log y := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop (waiting n (d+1)),hx] with y hy e
    obtain ⟨hl,hu,hk⟩ := ready hy
    have hy' : 0 < Real.log y := by linarith
    have h' := suppress e.1 e.2 hl hu n (d+1) hk
    rw [le_div_iff₀ (by positivity),pow_succ,← mul_assoc] at h'
    exact (le_div_iff₀ hy').mpr h'

end
end TargetLocalNoise

#print axioms TargetLocalNoise.waiting
#print axioms TargetLocalNoise.nextScale
#print axioms TargetLocalNoise.next_ge
#print axioms TargetLocalNoise.ready
#print axioms TargetLocalNoise.simultaneous
#print axioms TargetLocalNoise.zero_scaled
