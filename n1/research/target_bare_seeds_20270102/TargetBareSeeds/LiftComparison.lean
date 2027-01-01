import TargetBareSeeds.Selection
import TargetBareSeeds.Reversal

/-! Forward transport of the original cutoff comparison. All three numerical schedules survive verbatim. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
theorem gram_close (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    (hu : placed (p m) u) (hw : placed (p m) w) :
    close (fun n => Y.value c β m n (starred Y u ++ w))
      (fun n => seedGram X c β m n (liftWord (terms h k) u) (liftWord (terms h k) w)) := by
  have e := comparison_limit h k hc hp hN hb hu hw
  simp only [sum_get] at e
  exact e

theorem gram_event (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    {a : ℕ} {w : Fin a → Word Y.R} (hw : ∀ i, placed (p m) (w i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j, ‖Y.value c β m n (starred Y (w i) ++ w j) -
      seedGram X c β m n (liftWord (terms h k) (w i)) (liftWord (terms h k) (w j))‖ ≤ ε / 2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have e := gram_close h k hc hp hN hb (hw i) (hw j)
  filter_upwards [Metric.tendsto_nhds.mp e _ (half_pos he)] with n hn
  rw [dist_zero_right] at hn
  exact hn.le

def comparison_up (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    (P : X.WordComparison c β m) : Y.WordComparison c β m where
  β' := P.β'
  u := P.u
  M := P.M
  W t n w := sumPast P t n (liftWord (terms h k) w)
  close := by
    intro a w v hw hv ε he
    obtain ⟨t,H⟩ := select_once P hc (fun i => liftWord (terms h k) (w i))
      (fun i => placed_lift _ (hw i)) he
    refine ⟨t,?_⟩
    filter_upwards [H, gram_event h k hc hp hN hb (w := w) hw he] with n hn hg
    refine ⟨hn.1,hn.2.1,fun θ hθ i j => ?_⟩
    rw [starred_unique (X := Y) (hv i)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hg i j) (hn.2.2 θ hθ i j)).trans_eq (add_halves _))

end
end TargetBareSeeds

#print axioms TargetBareSeeds.gram_close
#print axioms TargetBareSeeds.gram_event
#print axioms TargetBareSeeds.comparison_up
