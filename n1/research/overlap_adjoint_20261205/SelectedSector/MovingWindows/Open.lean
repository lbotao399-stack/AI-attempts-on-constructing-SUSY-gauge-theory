import MovingWindows.Mean

/-! Positive orders alone receive the small scale. A strict derivative-rate increase gives a neighborhood estimate with no loss at order zero. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (motionCost motion_nn ordered slots)
open LocalRows (tau tau_nn)
open HeldChart (speed)
open AxialCopies (copied crosses center bond)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m l n N P : ℕ} [NeZero m] [NeZero l] {t t₀ W L D : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m} {e : Link m}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {J : Type} [Fintype J] (links : J ↪ Link (l*m))

theorem nearby {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E} {f : E → F} (ht : 0 < t) (hd : 0 ≤ D) (s : speed N u t D f) :
    ∀ᶠ w in 𝓝 u, speed N w t (D+1) f := by
  have v : ∀ᶠ w in 𝓝 u, ∀ i : Fin (N+1), 1 ≤ i.val →
      ‖iteratedFDeriv ℝ i.val f w‖ ≤ t*(D+1)^i.val := by
    apply eventually_all.mpr
    intro i
    by_cases lo : 1 ≤ i.val
    · have hi : i.val ≤ N := by omega
      have hn : (i.val : WithTop ℕ∞) ≤ N := by exact_mod_cast hi
      have b := (s.2 i.val lo hi).trans_lt (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (lt_add_one D) hd (by omega : i.val ≠ 0)) ht)
      exact ((s.1.continuous_iteratedFDeriv hn).norm.continuousAt.eventually
        (gt_mem_nhds b)).mono fun _ h _ => le_of_lt h
    exact Eventually.of_forall fun _ g => False.elim (lo g)
  filter_upwards [v] with w hw
  exact ⟨s.1,fun k lo hi => hw ⟨k,by omega⟩ lo⟩

theorem motion_le (N : ℕ) (h : n ≤ N) : motionCost N n ≤ motionCost N N := by
  have b : 0 ≤ FrozenLog.up*LocalRows.linkCost N :=
    mul_nonneg (zero_le_one.trans FrozenLog.up_le) (by linarith [LocalRows.link_large N])
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) b

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.nearby
#print axioms XuGap.MovingWindows.motion_le
