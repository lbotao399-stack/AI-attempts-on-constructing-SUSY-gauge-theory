import ExactContacts.StridePrice
import ExactContacts.EnvelopePrice

/-!
# A finite geometric sum of sublevel estimates controls a truncated inverse power
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {A : ℝ} {m k : ℕ}

theorem clipped_step [NeZero J] {f : Fin J → ℝ} (a : 0 ≤ A) (v : ℝ)
    (t : ((Finset.univ.filter (fun i => A < f i)).card:ℝ) ≤ v * J) :
    avg (fun i => min (f i) (A*2)) ≤ avg (fun i => min (f i) A) + A*v := by
  have j : 0 < J := NeZero.pos _
  have h (i : Fin J) :
      min (f i) (A*2) ≤ min (f i) A + A*(if A < f i then 1 else 0) := by
    split
    · next e => rw [min_eq_right e.le]; linarith only [min_le_right (f i) (A*2)]
    · next e => rw [min_eq_left (le_of_not_gt e),mul_zero,add_zero]; exact min_le_left _ _
  refine (avg_mono h).trans ?_
  rw [avg_add,avg_constant]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ a)
  rw [avg,Finset.sum_boole,Fintype.card_fin,div_le_iff₀ (by positivity)]
  exact t

theorem layers [NeZero J] {f : Fin J → ℝ} (a : 0 ≤ A) (v : ℕ)
    (t : ∀ k : ℕ, k < m → ((Finset.univ.filter (fun i => A*2^k < f i)).card:ℝ) ≤
      (v:ℝ)/4^k * J) :
    avg (fun i => min (f i) (A*2^m)) ≤ A * (1+2*v-2*v/2^m) := by
  induction m with
  | zero =>
    rw [pow_zero,mul_one,div_one,add_sub_cancel_right,mul_one]
    exact (avg_mono fun i => min_le_right _ A).trans_eq (avg_const _)
  | succ m ih =>
    have c := clipped_step (by positivity : 0 ≤ A*2^m) _ (t m (by omega))
    rw [pow_succ,←mul_assoc A]
    apply c.trans
    apply (add_le_add_right (ih fun k g => t k (by omega)) _).trans_eq
    rw [show (4:ℝ)^m = (2^m:ℝ)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num]
    field_simp
    ring

end ExactContacts.Fluctuation
