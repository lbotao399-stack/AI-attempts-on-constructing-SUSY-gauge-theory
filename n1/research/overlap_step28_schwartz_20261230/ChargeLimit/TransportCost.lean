import ChargeLimit.TransportPaid
import ChargeLimit.TransportNorm

/-! The product of initialization, endpoint, contraction and inverse costs before separating the two scale intervals. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

lemma combine_cost {A B U M D Z V : ℝ} (hu : 1 ≤ U) (hau : A ≤ U)
    (hb : 0 ≤ B) (hbu : B ≤ U) (hm : 0 ≤ M) (hd : 0 < D)
    (hsize : 1 ≤ 4 * Z * D) (hv : 0 ≤ V)
    (he : V ≤ (1+4*A) * (U*M * (5/2*B))) :
    V / D ≤ 50 * (Z * U^3) * M := by
  have hp : 0 ≤ U := by linarith
  have h₁ : V ≤ (5*U) * (U*M * (5/2*U)) :=
    he.trans (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbu (by norm_num)) (by positivity))
      (by positivity) (by positivity))
  rw [div_le_iff₀ hd]
  calc
    _ ≤ 4 * Z * D * V := le_mul_of_one_le_left hv hsize
    _ ≤ 4 * Z * D * ((5*U) * (U*M * (5/2*U))) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

variable {a : Run} {J : ℕ → Pair} {s : ℕ}

lemma Current.cost (h : Current a J) (e : a.Valid) (hs : a.error ≤ 1/10) (hi : s ≤ a.n+1) :
    ‖a.T.push (a.n+1) s a.breaking‖ / ‖J 0‖ ≤
    50 * (a.p.amplify 0 (a.n+1) * a.p.overhead 0 (a.n+1)^3) *
      a.p.ratio s (a.n+1) ^ (-(3/2:ℝ)) := by
  have ht := Nat.lt_succ_self a.n
  have hp := (e.1.frame s hi).pos
  have hz := (e.1.step a.n ht).ratio.cpos
  refine combine_cost (e.1.overhead_one _) (e.1.endpoint hi) hz.le (e.1.includes ht)
    (Real.rpow_nonneg (e.1.ratio_pos le_rfl _).le _) (h.pos e hs)
    (h.size e hs) (norm_nonneg _) ?_
  exact (e.breaking hs hi).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (e.1.tail_le s) (by positivity)) (by positivity))

end ChargeLimit.Transport
