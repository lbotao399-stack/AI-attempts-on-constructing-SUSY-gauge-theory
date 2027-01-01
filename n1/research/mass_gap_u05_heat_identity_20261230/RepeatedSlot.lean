import ThermalWords.FreeSlot

/-! A word with a repeated coordinate vanishes identically at every source rank, also for a singular matrix. -/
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

theorem repeated_value (M : Kernel N) (w : Fin k → Fin N) (h : ¬ Injective w) :
    value M w = 0 := by
  unfold value
  by_cases t : k ≤ N ∧ (N-k)%2=0
  · let r := (N-k)/2
    have hr : k + 2*r = N := by dsimp [r]; omega
    rw [ordered_balance M _ hr,div_eq_mul_inv]
    apply mul_eq_zero_of_left
    refine Finset.sum_eq_zero fun π _ => ?_
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ π (posAt N i.val) := by
      by_contra! hw
      apply h
      intro i j e
      rw [hw i,hw j] at e
      have v := congrArg Fin.val (π.injective e)
      rw [posAt_val (by omega),posAt_val (by omega)] at v
      exact Fin.ext v
    have e : singles (basisRow ∘ w) π = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [basisRow,hi]
    simp [integrand,e]
  · exact word_empty_degree _ _ t

omit [NeZero N] in
theorem append_available (h : Injective (Fin.addCases w ![b,j])) :
    available w b j := by
  constructor
  · intro e
    have g : Fin.natAdd k (0:Fin 2) = Fin.natAdd k (1:Fin 2) := by
      apply h
      simpa using e
    have v := congrArg Fin.val g
    simp at v
  · intro l e
    have g : Fin.castAdd 2 l = Fin.natAdd k (1:Fin 2) := by
      apply h
      simpa using e
    have v := congrArg Fin.val g
    change l.val = k+1 at v
    omega

#print axioms ThermalWords.repeated_value
#print axioms ThermalWords.append_available

end ThermalWords
end
