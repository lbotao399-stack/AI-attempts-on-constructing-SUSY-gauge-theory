import ChargeLimit.DiskMoment

/-! Uniformity in the volume. A central logarithmic loss bounded
by a constant times V suffices for a positive exponent independent
of the volume, the number of zeros and the function. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}

variable {D V : ℝ}

def exponent (D : ℝ) := 1 / (4 * (D / gain + 2))

lemma exponent_pos (hD : 0 ≤ D) : 0 < exponent D := by
  have hg := gain_pos
  unfold exponent
  positivity

lemma budget (hD : 0 ≤ D) (hv : 1 ≤ V) :
    ∃ n : ℕ, D*V ≤ (n:ℝ)*gain ∧ (n:ℝ)+1 ≤ (D / gain + 2)*V := by
  have hp : 0 ≤ D * V / gain :=
    div_nonneg (mul_nonneg hD (zero_le_one.trans hv)) gain_pos.le
  refine ⟨⌈D*V/gain⌉₊,(div_le_iff₀ gain_pos).mp (Nat.le_ceil _),?_⟩
  rw [add_mul,div_mul_eq_mul_div]
  linarith only [Nat.ceil_lt_add_one hp,hv]

lemma price_le {n : ℕ} {d : ℝ} (hD : 0 ≤ D) (hv : 1 ≤ V)
    (hn : (n:ℝ)+1 ≤ (D / gain + 2)*V) (hz : 0 ≤ loss M f x)
    (hd : d ≤ loss M f x / V) :
    Real.exp (exponent D * d) ^ 2 ≤ moment M f n x := by
  rw [pow_two,← Real.exp_add,moment,← two_mul]
  apply Real.exp_monotone
  have hθ := exponent_pos hD
  have hp : 0 < V := zero_lt_one.trans_le hv
  have hq : 0 < D / gain + 2 :=
    add_pos_of_nonneg_of_pos (div_nonneg hD gain_pos.le) zero_lt_two
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hθ.le)
    zero_le_two) ?_
  rw [exponent,show 2*(1/(4*(D/gain+2))*(loss M f x / V)) =
      loss M f x / (2*((D/gain+2)*V)) by field_simp; ring]
  exact div_le_div_of_nonneg_left hz (by positivity)
    (mul_le_mul_of_nonneg_left hn zero_le_two)

namespace Window
variable (I : Window a b c R) (h : Cap c R M f)
include I h

theorem exponential {H : ℝ → ℝ} (hD : 0 ≤ D) (hv : 1 ≤ V)
    (hc : loss M f c ≤ D*V)
    (hm : AEMeasurable H (volume.restrict (Ioc a b)))
    (hd : ∀ x ∈ Ioc a b, f x ≠ 0 → H x ≤ loss M f x / V) :
    (∀ᵐ x : ℝ ∂volume.restrict (Ioc a b), f x ≠ 0) ∧
    IntegrableOn (fun x => Real.exp (exponent D * H x) ^ 2) (Ioc a b) ∧
    (∫ x in Ioc a b, Real.exp (exponent D * H x) ^ 2) ≤ 36*R := by
  obtain ⟨n,hn,hs⟩ := budget hD hv
  have hb := I.moment_bound h n (hc.trans hn)
  have hq : ∀ᵐ x ∂volume.restrict (Ioc a b),
      Real.exp (exponent D * H x) ^ 2 ≤ moment M f n x := by
    filter_upwards [hb.nonzero,ae_restrict_mem measurableSet_Ioc] with x hx hi
    exact price_le hD hv hs
      (h.nonnegative (ball_subset_closedBall (h.inner (I.in_disk h.radius hi))) hx)
      (hd x hi hx)
  have hi : IntegrableOn (fun x => Real.exp (exponent D * H x) ^ 2) (Ioc a b) :=
    hb.integrable.mono' (((hm.const_mul _).exp.pow_const _).aestronglyMeasurable)
      (hq.mono fun _ hx => (Real.norm_of_nonneg (sq_nonneg _)).le.trans hx)
  exact ⟨hb.nonzero,hi,(integral_mono_ae hi hb.integrable hq).trans hb.bound⟩

end Window
end Disk
end ChargeLimit.Selection
