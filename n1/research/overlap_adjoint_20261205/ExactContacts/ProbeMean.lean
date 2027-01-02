import ExactContacts.TrialBlock
import ExactContacts.EnvelopePrice

/-!
# A bounded exponential test of small absolute values
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {B : ℝ} {F : Config n → ℂ} {L t : ℝ} {K : ℕ}

def probe (L t : ℝ) (v : ℂ) := Real.exp (L*damp t v)

theorem probe_continuous (L t : ℝ) : Continuous (probe L t) := by
  unfold probe damp
  fun_prop

theorem probe_le (p : 0 ≤ L) (y : 0 ≤ t) (v : ℂ) :
    probe L t v ≤ 1 + (Real.exp L * L) * damp t v := by
  have h := Real.add_one_le_exp (-(L*damp t v))
  rw [Real.exp_neg] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (L*damp t v)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h'
  have b := mul_nonneg p (damp_nonneg t v)
  have c := Real.exp_le_exp.mpr (mul_le_of_le_one_right p (damp_le y v))
  unfold probe
  linarith only [h',mul_le_mul_of_nonneg_right c b]

def intensity (d K J : ℕ) (R t : ℝ) := t * (price d J R ^ 4)^K

def sufficient (d K J : ℕ) (L : ℝ) : Prop :=
  Real.exp L * L * (1 + K * (4 * (2*d:ℕ) : ℝ)) ≤ J

omit [NeZero n] in
theorem damp_avg [NeZero J] (e : OnCurves d F) (p : 1 ≤ R) (b₀ : 1 ≤ B) (y : 0 ≤ t)
    (A U : Config n) (s : Finset (Link n)) (k : s.card ≤ K) (v : (J:ℝ) ≤ t*‖F A‖)
    (reach : ∀ l ∈ s, Reaches R B (A l) (U l)) :
    avg (fun z : Choices n J => damp (intensity d K J B t) (F (randomize R A U s z))) ≤
      (1 + K * (4 * (2*d:ℕ) : ℝ))/J := by
  have j : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
  have a : damp t (F A) ≤ 1/J := by
    rw [damp,Real.exp_neg,one_div]
    exact inv_anti₀ j (v.trans (by linarith only [Real.add_one_le_exp (t*‖F A‖)]))
  have c := price_one d (NeZero.pos J) b₀
  refine (avg_mono fun i => damp_mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (n:=4) c) k) y) _).trans
      ((block_avg e p b₀ y A U s reach).trans ?_)
  have b : 0 ≤ excess d J := by unfold excess; positivity
  refine (add_le_add a (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) (by positivity))).trans_eq ?_
  unfold excess
  ring

omit [NeZero n] in
theorem probe_avg [NeZero J] (e : OnCurves d F) (p : 1 ≤ R) (b₀ : 1 ≤ B) (y : 0 ≤ t)
    (A U : Config n) (s : Finset (Link n)) (k : s.card ≤ K) (v : (J:ℝ) ≤ t*‖F A‖)
    (reach : ∀ l ∈ s, Reaches R B (A l) (U l))
    (p₀ : 0 ≤ L) (h : sufficient d K J L) :
    avg (fun z : Choices n J => probe L (intensity d K J B t) (F (randomize R A U s z))) ≤ 2 := by
  have q : 0 ≤ intensity d K J B t := by unfold intensity; positivity
  refine (avg_mono (fun z => probe_le p₀ q (F (randomize R A U s z)))).trans ?_
  rw [avg_add,avg_const,avg_constant]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    (damp_avg e p b₀ y A U s k v reach) (by positivity : 0 ≤ Real.exp L * L)) _).trans ?_
  rw [←mul_div_assoc]
  have j : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
  unfold sufficient at h
  linarith only [(div_le_one j).mpr h]

end ExactContacts.Fluctuation
