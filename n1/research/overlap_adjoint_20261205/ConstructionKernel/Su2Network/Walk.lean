import Su2Network.Shell

/-! Each ordered occurrence carries its entire link and a path from the preceding occurrence. Joining the two endpoint paths can only shorten their total length. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

abbrev Label (n : ℕ) := Link n × Fin 3
abbrev Chart (n : ℕ) := Label n → ℂ

structure Window where
  rate : ℝ
  radius : ℝ
  rate_pos : 0 < rate
  radius_pos : 0 < radius

def Inside (r : ℝ) (z : Chart n) := ∀ a, ‖z a‖ ≤ r

def monomial (w : List (Label n)) (z : Chart n) := (w.map z).prod

theorem monomial_norm (w : List (Label n)) {z : Chart n} {r : ℝ} (hr : 0 ≤ r) (hz : Inside r z) :
    ‖monomial w z‖ ≤ r^w.length := by
  induction w with
  | nil => simp [monomial]
  | cons a w ih =>
    rw [show monomial (a::w) z = z a * monomial w z from rfl,norm_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hz a) ih (norm_nonneg _) hr

theorem monomial_append (u v : List (Label n)) (z : Chart n) :
    monomial (u++v) z = monomial u z * monomial v z := by simp [monomial]

def walk (x : Site n) (w : List (Label n)) (y : Site n) : ℕ :=
  match w with
  | [] => length x y
  | a :: u => length x a.1.1 + 1 + walk a.1.1 u y

variable [NeZero n]

theorem walk_left (x y z : Site n) (w : List (Label n)) :
    walk x w z ≤ length x y + walk y w z := by
  cases w with
  | nil => exact triangle x y z
  | cons a u =>
    rw [walk,walk]
    have := triangle x y a.1.1
    omega

theorem join (x y z : Site n) (u v : List (Label n)) :
    walk x (u++v) z ≤ walk x u y + walk y v z := by
  induction u generalizing x with
  | nil => exact walk_left x y z v
  | cons a u ih =>
    rw [List.cons_append,walk,walk]
    have := ih a.1.1
    omega

theorem to_mark (x y : Site n) {a : Label n} {w : List (Label n)} (h : a ∈ w) :
    length x a.1.1 ≤ walk x w y := by
  induction w generalizing x with
  | nil => simp at h
  | cons b w ih =>
    rw [walk]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have hh := ih b.1.1 h
    have ht := triangle x b.1.1 a.1.1
    omega

theorem endpoints (x y : Site n) (w : List (Label n)) : length x y ≤ walk x w y := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [walk]
    have hh := ih a.1.1
    have ht := triangle x a.1.1 y
    omega

def price (d : Window) (x y : Site n) (w : List (Label n)) (c : ℂ) : ℝ :=
  ‖c‖ * d.radius^w.length * Real.exp (d.rate * walk x w y)

omit [NeZero n] in
theorem price_nonneg (d : Window) (x y : Site n) (w : List (Label n)) (c : ℂ) :
    0 ≤ price d x y w c := by
  have := d.radius_pos
  unfold price
  positivity

theorem price_mul (d : Window) (x y z : Site n) (u v : List (Label n)) (a b : ℂ) :
    price d x z (u++v) (a*b) ≤ price d x y u a * price d y z v b := by
  have ht := d.radius_pos
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (join x y z u v)) d.rate_pos.le)
  rw [Nat.cast_add,mul_add,Real.exp_add] at he
  simp only [price,norm_mul,List.length_append,pow_add]
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ ‖a‖*‖b‖*(d.radius^u.length*d.radius^v.length))).trans_eq
  ring

omit [NeZero n] in
theorem price_eval (d : Window) (x y : Site n) (w : List (Label n)) (c : ℂ)
    {z : Chart n} (hz : Inside d.radius z) : ‖c * monomial w z‖ ≤ price d x y w c := by
  rw [norm_mul]
  have hh := d.rate_pos
  have hr := d.radius_pos
  exact (mul_le_mul_of_nonneg_left (monomial_norm w hr.le hz) (norm_nonneg c)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

end XuGap.Su2Construction.Network
end
