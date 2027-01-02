import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Paper.Target

/-! # Rotation of time in a compact family of ordered tests

At positive separation ε we rotate all real time arguments together.
The real part of the complex scaling parameter ranges over a strip.
The displacement of the times by ε is fixed throughout this rotation.
In particular no estimate at coincident Euclidean times is assumed. -/
namespace Paper.WickStrip
open Filter Set Complex
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {k : ℕ} {ε : ℝ}

def strip (ε : ℝ) : Set ℂ := {z | -(ε/2) < z.re} ∩ {z | z.re < ε/2}

def rotate (ε : ℝ) (z : ℂ) (x : Fin k → Space) (j : Fin k) (μ : Fin 4) : ℂ :=
  if μ = 3 then -I * (((ε * ((k:ℝ) - (j.val:ℝ)) : ℝ) : ℂ) + z * (x j 3 : ℂ))
  else x j μ

def ordered (ε t : ℝ) (x : Fin k → Space) (j : Fin k) : Space :=
  WithLp.toLp 2 fun μ => if μ = 3 then ε * ((k:ℝ) - (j.val:ℝ)) + t * x j 3 else x j μ

theorem strip_open (ε : ℝ) : IsOpen (strip ε) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem rotate_real (ε t : ℝ) (x : Fin k → Space) :
    rotate ε (t:ℂ) x = euclidean (ordered ε t x) := by
  funext j μ
  by_cases h : μ = 3
  · subst μ
    simp [rotate,ordered,euclidean]
  · simp [rotate,ordered,euclidean,h]

theorem rotate_I (ε : ℝ) (x : Fin k → Space) : rotate ε I x = shifted ε x := by
  funext j μ
  by_cases h : μ = 3
  · subst μ
    simp only [rotate,shifted,if_true,neg_mul,mul_add,← mul_assoc I I,I_mul_I]
    ring
  · simp [rotate,shifted,h]

theorem rotated_continuous (ε : ℝ) :
    Continuous (fun p : ℂ × (Fin k → Space) => rotate ε p.1 p.2) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro μ
  by_cases h : μ = 3 <;> simp only [rotate,h,if_true,if_false] <;> fun_prop

theorem rotated_differentiable (ε : ℝ) (x : Fin k → Space) :
    Differentiable ℂ (fun z => rotate ε z x) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  by_cases h : μ = 3 <;> simp only [rotate,h,if_true,if_false] <;> fun_prop

theorem ordered_lt_radius {R : ℝ} (hR : 0 < R) (hε : 0 < ε) {t : ℝ} (ht : |t| < (ε/R)/2) {x : Fin k → Space}
    (hx : ‖x‖ ≤ R) (i j : Fin k) (hij : i < j) :
    ordered ε t x j 3 < ordered ε t x i 3 := by
  have hb (p : Fin k) : |t*x p 3| < ε/2 := by
    rw [abs_mul]
    have ht' : |t| < ε/2/R := by rwa [div_right_comm ε 2 R]
    have hu : |x p 3| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (x p) 3).trans ((norm_le_pi_norm x p).trans hx)
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_lt ((lt_div_iff₀ hR).mp ht')
  have hi : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  change ε * ((k:ℝ) - (j.val:ℝ)) + t * x j 3 < ε * ((k:ℝ) - (i.val:ℝ)) + t * x i 3
  linarith only [mul_le_mul_of_nonneg_left hi hε.le,(abs_lt.mp (hb i)).1,(abs_lt.mp (hb j)).2]

theorem ordered_lt (hε : 0 < ε) {t : ℝ} (ht : |t| < ε/2) {x : Fin k → Space}
    (hx : ‖x‖ ≤ 1) (i j : Fin k) (hij : i < j) :
    ordered ε t x j 3 < ordered ε t x i 3 := by
  exact ordered_lt_radius (R:=1) zero_lt_one hε (t:=t) (by simpa only [div_one] using ht) hx i j hij

theorem rotate_mem_radius {R : ℝ} (hR : 0 < R) (hε : 0 < ε) {z : ℂ} (hz : z ∈ strip (ε/R)) {x : Fin k → Space}
    (hx : ‖x‖ ≤ R) : rotate ε z x ∈ tube k := by
  intro i j hij
  have ht := ordered_lt_radius hR hε (t:=z.re) (abs_lt.mpr hz) hx i j hij
  change ε * ((k:ℝ) - (j.val:ℝ)) + z.re * x j 3 <
    ε * ((k:ℝ) - (i.val:ℝ)) + z.re * x i 3 at ht
  have h : (rotate ε z x i 3 - rotate ε z x j 3).im < 0 := by
    simp [rotate]
    linarith only [ht]
  refine ⟨h,?_⟩
  unfold lorentzForm
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · simp only [metric,if_true,one_mul]
    exact mul_pos_of_neg_of_neg h h
  · intro μ _ hu
    simp [rotate,hu]
  · simp

theorem rotate_mem (hε : 0 < ε) {z : ℂ} (hz : z ∈ strip ε) {x : Fin k → Space}
    (hx : ‖x‖ ≤ 1) : rotate ε z x ∈ tube k := by
  exact rotate_mem_radius (R:=1) zero_lt_one hε (by simpa only [div_one] using hz) hx

theorem identity {F : ℂ → ℂ} (hε : 0 < ε) (hd : DifferentiableOn ℂ F (strip ε))
    (hr : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), F (t:ℂ) = 0) : F I = 0 := by
  have ho : (0:ℂ) ∈ strip ε := by simp [strip,hε]
  have hi : I ∈ strip ε := by simp [strip,hε]
  have hu : IsPreconnected (strip ε) :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), F z = 0 := by
    intro hn
    obtain ⟨t,h₁,h₂⟩ := (hr.and (ht.eventually hn)).exists
    exact h₂ h₁
  exact (hd.analyticOnNhd (strip_open ε)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hu ho hfreq hi

end
end Paper.WickStrip
