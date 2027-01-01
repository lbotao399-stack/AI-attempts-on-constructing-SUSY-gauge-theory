import ExactContacts.GaugeIntegral

/-!
# Absorbing the last time slice into an exponential in the four-volume
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}

theorem strip_balance (n : ℕ) [NeZero n] :
    3 * (3*(n-1)*n^3) + (9*n^3+3) = 9*n^4 + 3 := by
  calc
    _ = 9*((n-1)+1)*n^3+3 := by ring
    _ = _ := by rw [Nat.sub_add_cancel NeZero.one_le]; ring

theorem surface_bound (q : 1 ≤ K) (h : 0 < R) (e : R ≤ K^n) :
    R^(9*n^3+3) ≤ (K^12)^(n^4) := by
  refine (pow_le_pow_left₀ h.le e _).trans ?_
  rw [←pow_mul,←pow_mul]
  apply pow_le_pow_right₀ q
  have t := Nat.one_le_pow 3 n NeZero.one_le
  calc
    _ ≤ n * (12*n^3) := Nat.mul_le_mul_left n (by omega)
    _ = _ := by ring

theorem balanced_faces (q : 1 ≤ K) (h : 0 < R) (e : R ≤ K^n) :
    faceAverage R ^ (3*(n-1)*n^3) ≤
      ((65536:ℝ)^3*K^12)^(n^4) * R⁻¹^(9*n^4+3) := by
  have t : 3*(n-1)*n^3 ≤ 3*n^4 := by
    calc
      _ ≤ 3*n*n^3 := by gcongr; omega
      _ = _ := by ring
  have a := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 65536) t
  refine (pow_le_pow_left₀ (face_nonnegative R) (face_scale h) _).trans ?_
  rw [mul_pow,mul_pow,←pow_mul (65536:ℝ),←pow_mul R⁻¹,←strip_balance n,
    pow_add,mul_assoc ((65536:ℝ)^(3*n^4)), mul_left_comm ((K^12)^(n^4))]
  refine mul_le_mul a ?_ (by positivity) (by positivity)
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [inv_pow,←div_eq_mul_inv,one_le_div (by positivity)]
  exact surface_bound q h e

theorem fitted_scale (n : ℕ) (b : β ≤ (n:ℝ)^2) : Real.sqrt (β+1) ≤ (2:ℝ)^n := by
  have a : Real.sqrt (β+1) ≤ (n:ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]⟩
  exact a.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=n)))

end ExactContacts.Radial
