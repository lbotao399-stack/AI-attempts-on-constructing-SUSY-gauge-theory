import ExactContacts.MassColumns

/-!
# Uniform column estimates, before taking a ratio
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) {β m : ℝ} (a : 0 ≤ β) (u : 0 ≤ m) (v : m ≤ 1)

omit [NeZero n] in
theorem finite_price {f g : Config n → ℝ} (s : Integrable f (linkMeasure n))
    (t : Integrable g (linkMeasure n)) {C : ℝ} (h : ∀ U, |f U - g U| ≤ C) :
    |(∫ U, f U ∂linkMeasure n) - (∫ U, g U ∂linkMeasure n)| ≤ C := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  rw [←Real.norm_eq_abs,←integral_sub s t]
  simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const
    (μ:=linkMeasure n) (f:=fun U => f U - g U) (.of_forall fun U => (Real.norm_eq_abs _).le.trans (h U))

include a u v

theorem vacuum_error :
    |(Magnetic.vacuum b.n β m).re - (Magnetic.vacuum b.n β 0).re| ≤
      Real.exp β^(6*b.n^4) * Real.sqrt (Fintype.card (Slot b.n) * m) := by
  rw [probe_value b β u v,probe_value b β le_rfl zero_le_one]
  refine finite_price (probe_integrable b β u v) (probe_integrable b β le_rfl zero_le_one) fun U => ?_
  rw [probe,probe,deformed_zero,←mul_sub,abs_mul,abs_of_nonneg (gauge_positive _ _)]
  by_cases h : twistedGauge β U = 0
  · rw [h,zero_mul]; positivity
  have t := magnetic_reachable ((gauge_eq β U) ▸ h)
  exact mul_le_mul (gauge_ceiling β a U) (vacuum_change t.cross u v) (abs_nonneg _) (by positivity)

theorem weighted_error_mass {w : Point b.n → Point b.n → ℝ} {K : ℝ} (k : 1 ≤ K)
    (h : ∀ x y, |w x y| ≤ K) :
    |massiveIntegral β m w - massiveIntegral β 0 w| ≤
      (36*K)^(b.n^4) * (Real.exp β^(6*b.n^4) * Real.sqrt (Fintype.card (Slot b.n) * m)) := by
  let E := Real.exp β^(6*b.n^4) * Real.sqrt (Fintype.card (Slot b.n) * m)
  have p := zero_lt_one.trans_le k
  have e : 0 ≤ E := by unfold E; positivity
  refine finite_price (massive_integrable b _ _ _) (massive_integrable b _ _ _) fun U => ?_
  apply le_trans (b:=∑ _x : Point b.n, ∑ _y : Point b.n, K*E)
  · simp only [massiveColumn,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
    rw [←mul_sub,abs_mul,entry_zero b]
    exact mul_le_mul (h x y) (entry_error b β x y U a u v) (abs_nonneg _) p.le
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have j : K ≤ K^(b.n^4) := by simpa using pow_le_pow_right₀ k (Nat.one_le_pow 4 _ (NeZero.pos b.n))
  rw [show (36:ℝ) = 6*6 by norm_num,mul_pow,mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul (points_price b.n)
    (mul_le_mul (points_price b.n) (mul_le_mul_of_nonneg_right j e)
      (by positivity) (by positivity)) (by positivity) (by positivity)

end ExactContacts.Marked
