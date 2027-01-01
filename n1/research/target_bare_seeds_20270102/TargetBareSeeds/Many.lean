import TargetBareSeeds.Probes
import TargetBareSeeds.Volume

/-! One transfer for all lengths. The separation power K stays fixed and the maximum derivative depth is added once to the common test order. -/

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
def raise {V W : Type} (L : W → List (Term V)) (T : ℕ → Word V → ℂ)
    (m : ℕ) (w : Word W) : ℂ := ((liftWord L w).map (T m)).sum

theorem transfer_many {V W : Type} {T : ℕ → Word V → ℂ} {S : ℕ → Word W → ℂ}
    (L : W → List (Term V)) (e : ∀ m w, Separate (p m) w → S m w = raise L T m w)
    (manyT : many p T) : many p S := by
  intro A
  obtain ⟨C,K,j,H⟩ := manyT (labels L A)
  refine ⟨max (copies L A : ℝ) 1 * |C|,K,j+depth L A,?_⟩
  filter_upwards [H] with m hm
  intro ε w he h₁ ha hw box
  rw [e m w ⟨ε,he,hw⟩,raise]
  refine (total L A j K C (p m) ε he w ha (T m) ?_).trans
    (enlarge_C L A _ K C (p m) ε he w)
  intro u hu
  have sub := lift_inside hu
  exact hm ε u he h₁ (lift_member L ha hu) (sub.apart hw) (sub.cube box)

theorem raise_limit (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (b : X.Bounded c β)
    {φ : ℕ → ℕ} {T : ℕ → Word X.R → ℂ} (mono : StrictMono φ)
    (hl : X.CutoffLimit c β φ T) :
    Y.CutoffLimit c β φ (raise (terms h k) T) := by
  intro i v sep
  have e := (move_word h k hc hp (hN i) b (forward h k v) (by rwa [body_data])).2
  rw [body_data] at e
  have lim := sum_limit (liftWord (terms h k) v) (fun n => X.value c β i (φ n))
    (T i) (fun u hu => hl i u ((lift_inside hu).sep sep))
  exact close.limit ((show Tendsto _ _ _ from e).comp mono.tendsto_atTop) lim

theorem as_sum (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (b : X.Bounded c β)
    {φ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} (mono : StrictMono φ)
    (hl : Y.CutoffLimit c β φ S) (m : ℕ) (w : Word Y.R) (hs : Separate (p m) w) :
    S m w = raise (terms h k) (pull (embedSeed h k) S) m w := by
  have t := original_values h k hc hp (hN m) b mono hl (forward h k w) (by rwa [body_data])
  rw [body_data] at t
  exact t

include h k in
theorem many_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (b : X.Bounded c β) :
    (∀ φ S, StrictMono φ → Y.CutoffLimit c β φ S → many p S) ↔
    (∀ φ T, StrictMono φ → X.CutoffLimit c β φ T → many p T) := by
  constructor
  · intro H φ T mono hl
    have e := raise_limit h k hc hp hN b mono hl
    have seed := seed_limit h k e
    exact many_map (embedSeed h k) (fun i w hw => tendsto_nhds_unique (hl i w hw)
      (seed i w hw)) (H _ _ mono e)
  · intro H φ S mono hl
    exact transfer_many (terms h k) (as_sum h k hc hp hN b mono hl)
      (H _ _ mono (seed_limit h k hl))

end
end TargetBareSeeds

#print axioms TargetBareSeeds.raise
#print axioms TargetBareSeeds.transfer_many
#print axioms TargetBareSeeds.raise_limit
#print axioms TargetBareSeeds.as_sum
#print axioms TargetBareSeeds.many_iff
