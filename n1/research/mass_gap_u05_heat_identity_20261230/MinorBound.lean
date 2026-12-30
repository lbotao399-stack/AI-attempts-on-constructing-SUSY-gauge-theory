import ThermalWords.SingleEntry

/-! All coordinate minors of a skew contraction have modulus at most one, in the exact ordered convention, including the Pfaffian. -/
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

theorem exhausted (M D : Kernel N) (w : Fin k → Fin N) (hk : N ≤ k) :
    value M w = value D w ∧ ‖value M w‖ ≤ 1 := by
  rcases eq_or_lt_of_le hk with e|e
  · subst k
    by_cases g : Injective w
    · let π := Equiv.ofBijective w (Finite.injective_iff_bijective.mp g)
      have ht (X : Kernel N) : value X w = orientation π := top_word X π
      rw [ht M,ht D]
      refine ⟨rfl,?_⟩
      unfold orientation
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> simp [h]
    · simp [top_repeat M g,top_repeat D g]
  · have q (X : Kernel N) : value X w = 0 := word_empty_degree X _ (by omega)
    simp [q]

omit [NeZero N] in
theorem fresh_row (w : Fin k → Fin N) (h : k < N) : ∃ b, ∀ j, w j ≠ b := by
  by_contra! t
  have hc := Fintype.card_le_of_surjective w t
  simp only [Fintype.card_fin] at hc
  omega

theorem minor_bound (s : Skew M) (h : ‖M‖ ≤ 1) (w : Fin k → Fin N) :
    ‖value M w‖ ≤ 1 := by
  induction hq : N-k using Nat.strong_induction_on generalizing k M with
  | h q ih =>
    rcases lt_or_ge k N with hk|hk
    · obtain ⟨b,hb⟩ := fresh_row w hk
      rw [← endRow_self s hb]
      refine (row_bound s h M w b ?_).trans h
      exact fun A t u v => ih (N-(k+2)) (by omega) t u v rfl
    · exact (exhausted M M w hk).2

#print axioms ThermalWords.exhausted
#print axioms ThermalWords.fresh_row
#print axioms ThermalWords.minor_bound

end ThermalWords
end
