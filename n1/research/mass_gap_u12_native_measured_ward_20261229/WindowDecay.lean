import XuGap.WindowGrowth

/-!
# The actual rounded-depth damping estimate

The error survives arbitrary fixed inverse powers of the physical
regulator, with polynomial costs. A power of the inverse lattice
spacing is not admissible in that statement.
-/

noncomputable section
open Filter Topology
namespace XuGap.Measured.Window

theorem quadratic_absorption {c t : ℝ} (hc : 0 < c) (k : ℝ) (ht : 1 ≤ t)
    (h : (2*|k|+1)/c ≤ t) {v : ℝ} (hv : 0 ≤ v) (hb : v ≤ t+1) :
    k*v - c*t^2 ≤ -t := by
  have h₁ := (div_le_iff₀ hc).mp h
  have h₂ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans ht)
  have h₃ := mul_le_mul (le_abs_self k) (show v ≤ 2*t by linarith) hv (abs_nonneg k)
  nlinarith

theorem depth_rapid {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    Rapid θ (fun n => Real.exp (-(c * depth θ n))) := by
  intro k
  have hi := sqrt_infty hθ
  have ht : Tendsto (fun n => k * rootDepth θ n - c * depth θ n) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hi.eventually (eventually_ge_atTop 1),
      hi.eventually (eventually_ge_atTop ((2*|k|+1)/c)),
      hi.eventually (eventually_ge_atTop (-b))] with n hn h₁ h₂
    have q := quadratic_absorption hc k hn h₁ (root_nonneg θ n) (root_bounds θ n).2.2.le
    rw [Real.sq_sqrt (depth_nonneg _ _)] at q
    exact q.trans (neg_le.mp h₂)
  refine (Real.tendsto_exp_atBot.comp ht).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, ← Real.exp_add, sub_eq_add_neg]

theorem fine_rapid {θ L : ℝ} (hθ : 0 < θ) (hL : 1 < L) :
    Rapid θ (fun n => L^(-(depth θ n)/8)) := by
  have h := depth_rapid hθ (show 0 < Real.log L/8 from div_pos (Real.log_pos hL) (by norm_num))
  refine Rapid.mono h ?_
  filter_upwards with n
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hL)]
  exact le_of_eq (congrArg (fun x => |Real.exp x|) (by ring))

theorem mesh_rapid {θ L p A : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hL : 1 < L)
    (hA : 0 < A) (hp : 0 < p) :
    Rapid θ (fun n => (mesh A L n)^p) := by
  have h := depth_rapid hθ (mul_pos (Real.log_pos hL) hp)
  refine Rapid.mono ((controlled_const hθ (A^p)).rapid_mul h) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have l := zero_lt_one.trans hL
  rw [mesh, Real.mul_rpow hA.le (Real.rpow_pos_of_pos l _).le, ← Real.rpow_mul l.le,
    abs_mul, abs_mul, Real.rpow_def_of_pos l, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have m := mul_le_mul_of_nonneg_left (depth_le hθ' hn) (mul_pos (Real.log_pos hL) hp).le
  linarith

def fine (θ A L : ℝ) (n : ℕ) := L^(-(depth θ n)/8) + (mesh A L n)^((2 : ℝ)/5)

theorem fine_bound {θ L A : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hL : 1 < L)
    (hA : 0 < A) : Rapid θ (fine θ A L) :=
  (fine_rapid hθ hL).add (mesh_rapid hθ hθ' hL hA (by norm_num : (0 : ℝ) < 2/5))

/-- The absolute pair error on the same normalized law, with the
polynomial degree and the inverse physical mass loss left arbitrary. -/
theorem plateau_variation {θ L A : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hL : 1 < L)
    (hA : 0 < A) (C k : ℝ) (p : ℕ) {e : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, |e n| ≤ C * (1+(n:ℝ))^p * (sea θ L n)^(-k) * fine θ A L n) :
    Rapid θ e := by
  have hg := ((controlled_const hθ 1).add (controlled_nat hθ) hθ).pow hθ p
  have hm := ((controlled_const hθ C).mul hg).mul (controlled_sea_power hL θ (-k))
  exact (hm.rapid_mul (fine_bound hθ hθ' hL hA)).mono
    (h.mono fun _ hn => hn.trans (le_abs_self _))

#print axioms XuGap.Measured.Window.quadratic_absorption
#print axioms XuGap.Measured.Window.depth_rapid
#print axioms XuGap.Measured.Window.fine_rapid
#print axioms XuGap.Measured.Window.mesh_rapid
#print axioms XuGap.Measured.Window.fine
#print axioms XuGap.Measured.Window.fine_bound
#print axioms XuGap.Measured.Window.plateau_variation

end XuGap.Measured.Window
