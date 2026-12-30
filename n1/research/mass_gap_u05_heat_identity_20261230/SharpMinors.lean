import ThermalWords.MinorDifference

/-! Exactly one operator norm cost per remaining pair. The exponent counts the unsourced pairs of the original ordered polynomial. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}
variable [NeZero N]

theorem minor_lipschitz (s : Skew M) (h : ‖M‖ ≤ 1) (t : Skew D) (g : ‖D‖ ≤ 1)
    (w : Fin k → Fin N) :
    ‖value M w - value D w‖ ≤ (((N-k)/2:ℕ):ℝ) * ‖M-D‖ := by
  induction he : N-k using Nat.strong_induction_on generalizing k M D with
  | h q ih =>
    rcases le_or_gt (k+2) N with hk|hk
    · obtain ⟨b,hb⟩ := fresh_row w (by omega)
      rw [← endRow_self s hb,← endRow_self t hb]
      have step : q/2 = (N-(k+2))/2 + 1 := by omega
      rw [step,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (endRow D M w b) _).trans
      refine add_le_add (row_difference s h t g w b _ ?_) (row_replace t g M w b)
      intro A sa ha B sb hb v
      exact ih (N-(k+2)) (by omega) sa ha sb hb v rfl
    · have e : value M w = value D w := by
        rcases le_or_gt N k with p|p
        · exact (exhausted M D w p).1
        · have z (X : Kernel N) : value X w = 0 := word_empty_degree X _ (by omega)
          rw [z M,z D]
      rw [e,sub_self,norm_zero]
      positivity

theorem pfaffian_bound (s : Skew M) (h : ‖M‖ ≤ 1) :
    ‖pfaffianOrdered N M‖ ≤ 1 := by
  have e (X : Kernel N) : value X (Fin.elim0 : Fin 0 → Fin N) = pfaffianOrdered N X := by
    unfold value pfaffianOrdered
    congr 1
    funext j
    exact Fin.elim0 j
  rw [← e]
  exact minor_bound s h _

#print axioms ThermalWords.minor_lipschitz
#print axioms ThermalWords.pfaffian_bound

end ThermalWords
end
