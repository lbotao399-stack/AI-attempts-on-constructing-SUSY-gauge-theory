import ExactContacts.ChiralColumns

/-!
# A rank-independent finite-volume bound on the unscaled probe
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {β K : ℝ}

theorem column_cap (e : 0 ≤ β) (p q : Point n) (U : Config n) :
    0 ≤ differenceDensity β 1 p q U ∧ differenceDensity β 1 p q U ≤ Real.exp β^(6*n^4) := by
  by_cases h : twistedGauge β U = 0
  · rw [differenceDensity,h,zero_mul]
    exact ⟨le_rfl,by positivity⟩
  have a : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
  have r := magnetic_reachable a
  have g := magnetic_gw a
  have v := gauge_positive β U
  refine ⟨mul_nonneg v (difference_bounds g r p q zero_le_one).1,
    (mul_le_of_le_one_right v ((difference_bound_one g r p q).trans ?_)).trans (gauge_ceiling β e U)⟩
  by_cases c : PureKernel (Magnetic.overlap U)
  · rw [boosted_empty g r c zero_le_one,one_pow,one_mul]
    exact Real.sqrt_le_one.mpr ((show Balanced _ from r.cross).lift.bound)
  rw [boosted_zero g c]
  exact zero_le_one

theorem points_price (n : ℕ) [NeZero n] :
    (Fintype.card (Point n):ℝ) ≤ 6^(n^4) := by
  have a : (3:ℝ) ≤ 3^(n^4) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (Nat.one_le_pow 4 _ (NeZero.pos n))
  have h : (n:ℝ)^4 ≤ 2^(n^4) := by exact_mod_cast (Nat.lt_two_pow_self (n:=n^4)).le
  simp only [Point,Site,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]
  exact le_trans (le_of_eq (by ring : (n:ℝ) * (n*(n*n)) * 3 = (n:ℝ)^4 * 3))
    (mul_le_mul h a (by positivity) (by positivity))

theorem chiral_cap (e : 0 ≤ β) (k : 1 ≤ K)
    {w : Point n → Point n → ℝ} (a : ∀ p q, w p q ≤ K) :
    chiralIntegral β w 1 ≤ (36*K)^(n^4)*Real.exp β^(6*n^4) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have p := zero_lt_one.trans_le k
  have h : 0 < K * Real.exp β^(6*n^4) := by positivity
  have v (U : Config n) : chiralColumn β w 1 U ≤ (36*K)^(n^4)*Real.exp β^(6*n^4) := by
    apply le_trans (b:=∑ _x : Point n, ∑ _y : Point n, K * Real.exp β^(6*n^4))
    · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      exact mul_le_mul (a x y) (column_cap e x y U).2 (column_cap e x y U).1 p.le
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have s : K ≤ K^(n^4) := by simpa using pow_le_pow_right₀ k (Nat.one_le_pow 4 _ (NeZero.pos n))
    rw [show (36:ℝ) = 6*6 by norm_num,mul_pow,mul_pow,mul_assoc, mul_assoc]
    exact mul_le_mul (points_price n)
      (mul_le_mul (points_price n) (mul_le_mul_of_nonneg_right s (by positivity))
        h.le (by positivity)) (by positivity) (by positivity)
  simpa using integral_mono (chiral_integrable β w 1) (integrable_const _) v

end ExactContacts.Marked
