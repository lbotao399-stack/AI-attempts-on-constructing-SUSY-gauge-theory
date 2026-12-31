import ChargeLimit.ShellInputs
import ChargeLimit.ShellBudget

/-! Exponential locality pays the measured scalar and coefficient prices,
the derivative normalization and any additional root normalization as stated. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {f g : ℕ → ℝ}

variable {l : Fin k → Paper.Field} {u v : ℕ → ℂ}

def price (P : Regulators) (u v : ℕ → ℂ) (l : Fin k → Paper.Field) (α : Fin 4)
    (n : ℕ) := ‖ward (P.β n) (P.a n)‖ *
      amount (u n) (v n) (P.N n) (P.β n) P.c (P.Z n) l α

lemma price_nonneg (h : P.Scaling) (u v : ℕ → ℂ) (l : Fin k → Paper.Field)
    (α : Fin 4) (n : ℕ) : 0 ≤ price P u v l α n :=
  mul_nonneg (norm_nonneg _) (amount_nonneg _ _ _ _ h.cutoff _ _ _)

theorem paid (h : P.Scaling) (hm : Moments P k) (hl : Letters P l)
    (hu : Slow P (fun n => ‖u n‖)) (hv : Slow P (fun n => ‖v n‖)) (α : Fin 4) :
    Slow P (price P u v l α) := by
  have hc := hm.cost h (q:=k+1) le_rfl
  have hs := hm.cost h (q:=k) (by omega)
  have h₁ := hu.mul (hc.mul ((Slow.constant h (Cross.linkCost α k 1)).mul hl))
  have h₂ := hv.mul (hs.mul ((Slow.constant h (Cross.spinCost α k 1 1)).mul hl))
  apply (((Slow.constant h 4).mul (Slow.reciprocal h)).mul (h₁.add h₂)).mono
    (Eventually.of_forall (price_nonneg h u v l α))
  filter_upwards [h.coupling.eventually (eventually_ge_atTop 1)] with n hn
  exact scale_bound (u n) (v n) (P.N n) (h.positive n) hn h.cutoff (P.Z n) l α

theorem ray_bound (a : ℝ) (δ : ℝ) :
    Tail.ray (radius a δ) ≤ Real.exp (-(Tail.exponent/4*δ) * a⁻¹) := by
  rw [Tail.ray,Real.exp_le_exp]
  have hx := Tail.exponent_pos
  refine (mul_le_mul_of_nonpos_left (Nat.le_ceil (δ/a))
    (neg_nonpos.mpr (by positivity : 0 ≤ Tail.exponent/4))).trans ?_
  rw [div_eq_mul_inv δ]
  exact le_of_eq (by ring)

theorem decay (hf : Slow P f) (hp : ∀ n, 0 ≤ f n) (hd : 0 < δ) :
    Tendsto (fun n => f n * Tail.ray (radius (P.a n) δ)) atTop (𝓝 0) := by
  have he := Tail.exponent_pos
  exact squeeze_zero (fun n => mul_nonneg (hp n) (Tail.ray_pos _).le)
    (fun n => mul_le_mul_of_nonneg_left (ray_bound (P.a n) δ) (hp n))
    (hf (Tail.exponent/4*δ) (by positivity))

end ChargeLimit.Separated
