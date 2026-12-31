import ChargeLimit.DiskWindow

/-! Exponential integrability of the logarithmic loss. A uniform
bound on the circle and a lower bound at the center suffice. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}

structure Estimate (a b R M : ℝ) (f : ℂ → ℂ) (n : ℕ) : Prop where
  nonzero : ∀ᵐ x : ℝ ∂volume.restrict (Ioc a b), f x ≠ 0
  integrable : IntegrableOn (moment M f n) (Ioc a b)
  bound : (∫ x in Ioc a b, moment M f n x) ≤ 36*R

namespace Window
variable (I : Window a b c R) (h : Cap c R M f)
include I h

lemma estimate {n : ℕ} {v : ℝ → ℝ} (hi : IntegrableOn v (Ioc a b))
    (hb : (∫ x in Ioc a b, v x) ≤ 36*R)
    (hm : ∀ᵐ x : ℝ ∂volume.restrict (Ioc a b), f x ≠ 0 ∧ moment M f n x ≤ v x) :
    Estimate a b R M f n := by
  have hu : IntegrableOn (moment M f n) (Ioc a b) :=
    hi.mono' (I.measurable_moment h n) (hm.mono fun x hx =>
      (Real.norm_of_nonneg (Real.exp_pos _).le).le.trans hx.2)
  exact ⟨hm.mono fun _ x => x.1,hu,(integral_mono_ae hu hi (hm.mono fun _ x => x.2)).trans hb⟩

lemma terminal {n : ℕ} (hb : loss M f c ≤ (n:ℝ)*gain)
    (hn : ∀ z ∈ closedBall c (4*R), f z ≠ 0) : Estimate a b R M f n := by
  refine I.estimate h (v:=fun _ => 3) (integrableOn_const (by simp [Real.volume_Ioc])) ?_ ?_
  · rw [setIntegral_const,smul_eq_mul]
    linarith only [I.length,h.radius]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact ⟨hn _ (I.in_disk h.radius hx),h.terminal hb hn (I.size x (Ioc_subset_Icc_self hx))⟩

lemma successor {n : ℕ} (hw : w ∈ closedBall c (4*R)) (hf : f w = 0)
    (ih : Estimate a b R M (remove R w f) n) : Estimate a b R M f (n+1) := by
  obtain ⟨hk,hb⟩ := I.kernel_bound h.radius hw
  have hi := ih.integrable.const_mul (prior n)
  have hj := hk.const_mul (fresh n)
  refine I.estimate h (v:=fun x => prior n * moment M (remove R w f) n x +
    fresh n * kernel (9*R) w.re x) (hi.add hj) ?_ ?_
  · rw [integral_add hi hj,integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih.bound (prior_pos n).le)
      (mul_le_mul_of_nonneg_left hb (fresh_pos n).le)).trans_eq ?_
    rw [← add_mul,split,one_mul]
  filter_upwards [ih.nonzero,(volume.restrict (Ioc a b)).ae_ne w.re] with x hx he
  exact ⟨(cost_remove (M:=M) h.radius hf he hx).1,mix n h.radius hf he hx⟩

theorem moment_bound (n : ℕ) (hb : loss M f c ≤ (n:ℝ)*gain) : Estimate a b R M f n := by
  induction n generalizing f with
  | zero =>
    apply I.terminal h hb
    intro w hw hf
    rw [Nat.cast_zero,zero_mul] at hb
    linarith only [(h.remove_cap hw hf).base,h.lower_cost hw hf,hb,gain_pos]
  | succ n ih =>
    by_cases hn : ∀ z ∈ closedBall c (4*R), f z ≠ 0
    · exact I.terminal h hb hn
    push Not at hn
    obtain ⟨w,hw,hf⟩ := hn
    refine I.successor h hw hf (ih (h.remove_cap hw hf) ?_)
    rw [Nat.cast_succ] at hb
    linarith only [h.lower_cost hw hf,hb]

end Window
end Disk
end ChargeLimit.Selection
