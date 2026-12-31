import ChargeLimit.LatticeLinear

/-! Subexponential growth in inverse physical spacing.
There is no restriction on the speed of the volume limit in this definition. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {f g : ℕ → ℝ}

def Slow (P : Regulators) (f : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => f n * Real.exp (-ε * (P.a n)⁻¹)) atTop (𝓝 0)

theorem inverse (h : P.Scaling) : Tendsto (fun n => (P.a n)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (show Tendsto P.a atTop (𝓝[>] 0) from
    tendsto_nhdsWithin_iff.mpr ⟨h.spacing,Eventually.of_forall h.positive⟩)

namespace Slow

lemma powers (h : P.Scaling) (d : ℕ) : Slow P (fun n => (P.a n)⁻¹ ^ d) := by
  intro ε he
  simpa only [Function.comp_def,Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) ε he).comp (inverse h)

lemma constant (h : P.Scaling) (c : ℝ) : Slow P (fun _ => c) := by
  intro ε he
  simpa only [Function.comp_def,pow_zero,one_mul,mul_zero] using
    (powers h 0 ε he).const_mul c

lemma reciprocal (h : P.Scaling) : Slow P (fun n => (P.a n)⁻¹) := by
  simpa only [pow_one] using powers h 1

lemma add (hf : Slow P f) (hg : Slow P g) : Slow P (fun n => f n + g n) := by
  intro ε he
  simpa only [add_mul,add_zero] using (hf ε he).add (hg ε he)

lemma mul (hf : Slow P f) (hg : Slow P g) : Slow P (fun n => f n * g n) := by
  intro ε he
  have h := (hf _ (half_pos he)).mul (hg _ (half_pos he))
  rw [zero_mul] at h
  exact h.congr' (Eventually.of_forall fun n => by
    rw [mul_mul_mul_comm,← Real.exp_add]
    congr 2
    ring)

lemma absolute (hf : Slow P f) : Slow P (fun n => |f n|) := by
  intro ε he
  simpa only [abs_mul,abs_of_pos (Real.exp_pos _),abs_zero] using (hf ε he).abs

lemma mono (hg : Slow P g) (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : Slow P f := by
  intro ε he
  refine squeeze_zero' ?_ ?_ (hg ε he)
  · exact hf.mono fun n hn => mul_nonneg hn (Real.exp_pos _).le
  exact h.mono fun n hn => mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le

end Slow

end ChargeLimit.Separated
