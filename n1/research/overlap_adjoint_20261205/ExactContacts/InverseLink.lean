import ExactContacts.InverseCoordinate

/-!
# Uniform inverse moments for the nonlinear SU(2) trial on one link
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {B r η : ℝ} {m : ℕ} {F : Config n → ℂ} {q : Fin 4 → ℝ}
omit [NeZero n]

theorem inverse_part (e : OnCurves d F)
    (w : radiusSq q = 1) (h : ∀ i, |q i| ≤ 1) (p : 1 ≤ R) (b : 1 ≤ B)
    (a₀ : Fits R B q) (y : 0 ≤ r) (t : 0 < η) (u₀ : J = 4^m) (q₀ : max 1 (r/η) ≤ 2^m)
    (U : Config n) (l : Link n) (v : SU2) (k : ℕ) (g : k ≤ 4) :
    avg (fun z : Sample J => inverseTest d r η
      (F (Function.update U l (step (partialRow q R k z) * v)))) ≤
      (rowPrice d B)^k * inverseTest d r η (F (Function.update U l (step q * v))) := by
  haveI : NeZero J := ⟨by rw [u₀]; positivity⟩
  induction k with
  | zero =>
    have a (z : Sample J) : partialRow q R 0 z = q := by ext i; simp [partialRow]
    simp only [a,pow_zero,one_mul,avg_const,le_refl]
  | succ k ih =>
    let j : Fin 4 := ⟨k,by omega⟩
    have a := inverse_coordinate e w h p b a₀ y t u₀ q₀ U l v j
    rw [←avg_replace _ j]
    refine (avg_mono a).trans ?_
    rw [avg_constant,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le_one.trans (row_one _ b))

theorem inverse_link (e : OnCurves d F) (p : 1 ≤ R) (b : 1 ≤ B)
    (y : 0 ≤ r) (t : 0 < η) (u₀ : J = 4^m) (q₀ : max 1 (r/η) ≤ 2^m)
    (U : Config n) (l : Link n) (v u : SU2) (reach : Reaches R B u v) :
    avg (fun z : Sample J => inverseTest d r η
      (F (Function.update U l (step (draw R z) * v)))) ≤
      (rowPrice d B)^4 * inverseTest d r η (F (Function.update U l u)) := by
  obtain ⟨q,w,h,a₀,g⟩ := reach
  have a (z : Sample J) : partialRow q R 4 z = draw R z := by
    ext i
    exact if_pos i.isLt
  simpa only [a,g,inv_mul_cancel_right] using inverse_part e w h p b a₀ y t u₀ q₀ U l v 4 le_rfl

end ExactContacts.Fluctuation
