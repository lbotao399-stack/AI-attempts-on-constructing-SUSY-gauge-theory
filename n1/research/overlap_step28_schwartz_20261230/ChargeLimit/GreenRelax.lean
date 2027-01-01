import ChargeLimit.GreenRows

/-! An affine iteration for solving the projected Hessian equation at any chart point. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {F G : Field N}

def relax (s : ℝ) (X F Y : Field N) :=
  mask N Y - L.step • (block c s X (mask N Y) - mask N F)

lemma relax_free (s : ℝ) (X F Y : Field N) : Free (L.relax s X F Y) :=
  (masked Y).sub (((block_free _ _).sub (masked _)).smul _)

lemma relax_sq (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F Y Z : Field N) :
    sq (L.relax s X F Y - L.relax s X F Z) ≤ L.ratio^2 * sq (Y-Z) := by
  rw [relax,relax,sub_sub_sub_comm,← smul_sub,sub_sub_sub_cancel_right,
    ← map_sub (block c s X),← map_sub (mask N)]
  exact (L.squeeze (L.block_lower hs hx (masked (Y-Z))) (L.block_sq hs hx (mask N (Y-Z)))).trans
    (mul_le_mul_of_nonneg_left (mask_sq (Y-Z)) (sq_nonneg L.ratio))

lemma relax_powers (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F Y Z : Field N) (n : ℕ) :
    sq ((L.relax s X F)^[n] Y - (L.relax s X F)^[n] Z) ≤ (L.ratio^n)^2 * sq (Y-Z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ L.ratio n,mul_pow,
      mul_comm _ (L.ratio^2),mul_assoc]
    exact (L.relax_sq hs hx _ _ _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

lemma relax_step (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius)
    {i : Index N} (he : F i = G i) (h : ∀ j, Near 1 i j → Y j = Z j) :
    L.relax s X F Y i = L.relax s X G Z i := by
  have hm (j) (k : Near 1 i j) := mask_local (h j k)
  simp only [relax,Pi.sub_apply,Pi.smul_apply,mask_local he,hm i (Near.refl _ _),
    block_small (L.ready hs hx) hm]

lemma relax_cone (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius)
    {i : Index N} (n : ℕ) (he : ∀ j, Near n i j → F j = G j)
    (h : ∀ j, Near n i j → Y j = Z j) :
    (L.relax s X F)^[n] Y i = (L.relax s X G)^[n] Z i := by
  induction n generalizing i with
  | zero => exact h i (Near.refl _ _)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply L.relax_step hs hx (he i (Near.refl _ _))
    intro j hj
    exact ih (fun k hk => he k ((hj.add hk).mono (by omega)))
      (fun k hk => h k ((hj.add hk).mono (by omega)))

end Bounds

end ChargeLimit.Chart
