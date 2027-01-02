import ExactContacts.TiltedReads

/-!
# A bound for one local test, uniform in location and cutoff
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb
variable {L t C : ℝ} {K : ℕ}

theorem read_mean (b : Geometry) (β : ℝ) {F : Config b.n → ℂ} (c : Continuous F)
    (L t : ℝ) (T : Finset (Site b.n)) :
    (∫ U, L * reads T F t U * weight false β U ∂linkMeasure b.n) =
      T.card * (L * ∫ U, damp t (F U) * weight false β U ∂linkMeasure b.n) := by
  have h (x : T) : Continuous (fun U => damp t (F ((shift x.val).cfg U))) := by
    have a : Continuous (shift x.val).cfg := continuous_pi fun _ => continuous_apply _
    exact (continuous_const.mul (c.comp a).norm).neg.rexp
  simp only [reads,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finset_sum]
  · have y (x : T) := absolute_move b (shift x.val) β (fun U => damp t (F U))
    simp only [y,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring
  exact fun x _ => ((h x).mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem single_test (b : Geometry) [NeZero J] {F : Config b.n → ℂ}
    {s : Finset (Link b.n)}
    (g : 0 ≤ β) (c : Continuous F) (r : Supported s F)
    (k : s.card ≤ K) (a₀ : SampleBound s F L t (Real.sqrt (β+1)) J) (p : 1 ≤ C)
    (z : (∫ U, envelope β (Real.sqrt (β+1)) U ∂linkMeasure b.n) ≤ C^(b.n^4) * mass false b.n β) :
    L * (∫ U, damp t (F U) * weight false β U
          ∂linkMeasure b.n) ≤ chargeCost K C * mass false b.n β := by
  obtain ⟨T,w,a⟩ := packing s
  have n : 0 < b.n^4 := pow_pos (NeZero.pos _) _
  have m : 0 < T.card := Nat.pos_of_ne_zero (fun eq => by rw [eq,zero_mul] at a; omega)
  have j : b.n^4 ≤ T.card * (K^2+1) := a.trans (by gcongr)
  have q : 1 ≤ Real.sqrt (β+1) := Real.one_le_sqrt.mpr (by linarith)
  have u := packed_integral b g q (Real.sq_sqrt (by positivity)) c r w a₀
  have o := u.trans (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 2^T.card))
  rw [←mul_assoc] at o
  have d' := o.trans (mul_le_mul_of_nonneg_right (total_charge p j) (positive b false g).le)
  have f := exponential_mean b β ((T.card:ℝ)*chargeCost K C)
    (show Continuous (fun U => L * reads T F t U) from
      continuous_const.mul (read_continuous c t T)) d'
  rw [read_mean b β c,mul_assoc (T.card:ℝ) (chargeCost K C)] at f
  exact le_of_mul_le_mul_left f (by positivity)

end ExactContacts.Fluctuation
