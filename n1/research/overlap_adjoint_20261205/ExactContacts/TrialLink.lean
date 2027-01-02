import ExactContacts.TrialIncrement

/-!
# The entire one-link average with a uniform cost
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {B : ℝ} {F : Config n → ℂ} {s : ℝ} {q : Fin 4 → ℝ}
omit [NeZero n]
variable [NeZero J]

theorem part_avg (e : OnCurves d F) (w : radiusSq q = 1) (h : ∀ i, |q i| ≤ 1)
    (p : 1 ≤ R) (b₀ : 1 ≤ B) (y : 0 ≤ s) (U : Config n) (l : Link n) (v : SU2)
    (a₀ : Fits R B q) (m : ℕ) (b : m ≤ 4) :
    avg (fun z : Sample J => damp (s * price d J B ^ m)
      (F (Function.update U l (step (partialRow q R m z) * v)))) ≤
      damp s (F (Function.update U l (step q * v))) + m * excess d J := by
  induction m with
  | zero =>
    have t (z : Sample J) : partialRow q R 0 z = q := by ext i; simp [partialRow]
    simp only [t,pow_zero,mul_one,avg_const,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ m ih =>
    let j : Fin 4 := ⟨m,by omega⟩
    have u := zero_le_one.trans (price_one d (NeZero.pos J) b₀)
    have a := coordinate_avg (J:=J) e w h p b₀ a₀ (mul_nonneg y (pow_nonneg u m)) U l v j
    rw [pow_succ,←mul_assoc,←avg_replace _ j]
    refine (avg_mono a).trans ?_
    rw [avg_add,avg_const]
    exact (add_le_add_right (ih (by omega)) _).trans_eq (by push_cast; ring)

theorem link_avg (e : OnCurves d F) (p : 1 ≤ R) (b₀ : 1 ≤ B) (y : 0 ≤ s) (U : Config n)
    (l : Link n) (v u : SU2) (reach : Reaches R B u v) :
    avg (fun z : Sample J => damp (s * price d J B ^ 4)
      (F (Function.update U l (step (draw R z) * v)))) ≤
      damp s (F (Function.update U l u)) + 4 * excess d J := by
  obtain ⟨q,w,h,a₀,g⟩ := reach
  have t (z : Sample J) : partialRow q R 4 z = draw R z := by
    ext i
    exact if_pos i.isLt
  simpa only [t,g,inv_mul_cancel_right,Nat.cast_ofNat] using part_avg (J:=J) e w h p b₀ y U l v a₀ 4 le_rfl

omit [NeZero J] in
theorem draw_distance (p : 1 ≤ R) (z : Sample J) :
    ‖(1:Mat2)-fundamental (step (draw R z))‖ ≤ 4/R := by
  apply step_distance _ p
  · simpa only [if_pos rfl] using (trial_range p 0 (z 0)).1
  intro i h
  have t := trial_range p i (z i)
  rw [if_neg h,zero_add] at t
  rw [draw,abs_of_nonneg t.1]
  exact t.2

end ExactContacts.Fluctuation
