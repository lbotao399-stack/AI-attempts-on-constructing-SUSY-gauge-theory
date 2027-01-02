import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Growth of a polynomial on a smaller zero-free disk

Each root, counted with multiplicity, contributes at most exp (‖z‖ / r)
relative to the value at the origin. This uses only the location of the
zeros, so a nonvanishing compensating scalar needs no quantitative bound.
-/
namespace Paper.Occupied
open Polynomial

private theorem mass_root_product (s : Multiset ℂ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ w ∈ s, r ≤ ‖w‖) (z : ℂ) :
    ‖(s.map (z - ·)).prod‖ ≤ Real.exp (‖z‖ / r) ^ s.card * ‖(s.map ((0:ℂ) - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have hw := hs w (Multiset.mem_cons_self _ _)
    have hzw : ‖z - w‖ ≤ Real.exp (‖z‖ / r) * ‖(0:ℂ) - w‖ := by
      rw [zero_sub,norm_neg]
      calc
        _ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
        _ = (‖z‖ / r)*r + ‖w‖ := by rw [div_mul_cancel₀ _ hr.ne']
        _ ≤ (‖z‖ / r)*‖w‖ + ‖w‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hw (by positivity)) _
        _ = (‖z‖ / r + 1)*‖w‖ := by rw [add_mul,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)
    have hi := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ,
      Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact (mul_le_mul hzw hi (norm_nonneg _) (by positivity)).trans_eq (by ac_rfl)

/-- No assumption of positivity or reality of coefficients is needed. -/
theorem mass_disk_norm (Q : Polynomial ℂ) {r : ℝ} (hr : 0 < r)
    (hz : ∀ z : ℂ, ‖z‖ < r → Q.eval z ≠ 0) (z : ℂ) :
    ‖Q.eval z‖ ≤ Real.exp ((Q.natDegree:ℝ) * ‖z‖ / r) * ‖Q.eval 0‖ := by
  have hs : ∀ w ∈ Q.roots, r ≤ ‖w‖ := by
    intro w hw
    exact le_of_not_gt fun h => hz w h (mem_roots'.mp hw).2
  have h := IsAlgClosed.splits Q
  rw [h.eval_eq_prod_roots z,h.eval_eq_prod_roots 0,norm_mul,norm_mul,
    h.natDegree_eq_card_roots,mul_div_assoc,Real.exp_nat_mul]
  exact (mul_le_mul_of_nonneg_left (mass_root_product Q.roots hr hs z)
    (norm_nonneg Q.leadingCoeff)).trans_eq (by ac_rfl)

theorem mass_disk_abs (P : Polynomial ℝ) {r m : ℝ} (h0 : 0 < P.eval 0) (hr : 0 < r)
    (hz : ∀ z : ℂ, ‖z‖ < r → P.eval₂ (algebraMap ℝ ℂ) z ≠ 0)
    (hm : 0 ≤ m) (hd : (P.natDegree : ℝ) * m ≤ r) :
    |P.eval m| ≤ Real.exp 1 * P.eval 0 := by
  have h := mass_disk_norm (P.map (algebraMap ℝ ℂ)) hr
    (by intro z hs; rw [eval_map]; exact hz z hs) ((algebraMap ℝ ℂ) m)
  have hco (x : ℝ) : (algebraMap ℝ ℂ) x = (x:ℂ) := rfl
  rw [eval_map_apply,← map_zero (algebraMap ℝ ℂ),eval_map_apply,natDegree_map,
      hco,hco,hco,
      Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_of_nonneg hm,Real.norm_of_nonneg h0.le] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((div_le_one hr).mpr hd)) h0.le)

theorem mass_disk_bound (P : Polynomial ℝ) {r m : ℝ} (h0 : 0 < P.eval 0) (hr : 0 < r)
    (hz : ∀ z : ℂ, ‖z‖ < r → P.eval₂ (algebraMap ℝ ℂ) z ≠ 0)
    (hm : 0 ≤ m) (hd : (P.natDegree : ℝ) * m ≤ r) :
    P.eval m ≤ Real.exp 1 * P.eval 0 :=
  (le_abs_self _).trans (mass_disk_abs P h0 hr hz hm hd)

end Paper.Occupied
