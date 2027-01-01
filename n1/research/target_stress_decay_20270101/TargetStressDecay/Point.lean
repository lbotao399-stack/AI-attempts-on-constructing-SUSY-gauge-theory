import TargetStressDecay.Weak
import TargetStressDecay.Outer
import TargetStressDecay.High

/-! Take the limit of intermediate energies before the point limit. Uniform boundedness is proved before either limit. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H

def LocalAction (P : ℝ → Op) (B : ℝ → ℝ) (T : Op) (a b E L : ℝ) (N : ℕ) : Prop :=
  ∃ (K : ℝ → Op) (D : ℕ → ℝ → Op) (Y : ℕ → Op) (z : ℂ),
    Test P K B a b E L N ∧
    (∀ n, Compress P (D n)) ∧
    (∀ n x, 0 < x → ‖D n x‖ ≤ B x) ∧
    (∀ n, Weak atTop (trunc P K (D n) E) (Y n)) ∧
    ‖z‖ = 1 ∧ Weak atTop Y (z • T)

theorem point {P : ℝ → Op} {B : ℝ → ℝ} {T : Op}
    {a b C E L : ℝ} {N m : ℕ}
    (c : Cuts P) (v : ∀ x, 0 < x → 0 ≤ B x)
    (u : 0 ≤ a) (w : 0 ≤ b) (p : 0 < E) (q : 0 < L)
    (h : ∀ j, B (level E j) ≤ C * E^5 * 2^(m*j)) (s : 2*m < N)
    (loc : LocalAction P B T a b E L N) :
    ‖T‖ ≤ (2*a) * (L/E)^4 * B E^2 +
      (2*b*C^2) * (L/E)^4 * E^10 / L^N * ∑' j, shell m N j := by
  obtain ⟨K,D,Y,z,t,d,r,middle,phase,wk⟩ := loc
  have f := shell_positive m N
  have bound := weak_bound (T := z • T) (C := (2*a) * (L/E)^4 * B E^2 +
      (2*b*C^2) * (L/E)^4 * E^10 / L^N * ∑' j, shell m N j) (by positivity) wk
  rw [norm_smul, phase, one_mul] at bound
  apply bound
  refine Eventually.of_forall fun n => weak_bound (by positivity) (middle n) ?_
  let D' := (2*b*C^2) * (L/E)^4 * E^10 / L^N
  have diff := fun j => (adjacent c p t (d n) (r n) j).trans
    (adjacent_scale (N := N) w p q v h j)
  refine Eventually.of_forall fun k => (partial_bound (starting c p t (r n E p))
    diff ((shell_sum s).1.mul_left D') k).trans_eq ?_
  rw [tsum_mul_left]

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem of_local {P : ℝ → Op} {B : ℝ → ℝ} {F : κ → ℝ → Op}
    {a b C e : ℝ} {N m : ℕ}
    (c : Cuts P) (v : ∀ x, 0 < x → 0 ≤ B x) (u : 0 ≤ a) (w : 0 ≤ b)
    (h : ∀ E, 0 < E → E ≤ e → ∀ j, B (level E j) ≤ C * E^5 * 2^(m*j))
    (s : 2*m < N)
    (loc : ∀ E, 0 < E → E ≤ e → ∀ L, 4 ≤ L →
      ∀ i, LocalAction P B (F i (E/2)) a b E L N) :
    Commutator B (height F) (2*a) (2*b*C^2) e m N := by
  intro E p q L x
  exact height_le fun i => point c v u w p (by linarith) (h E p q) s (loc E p q L x i)

end
end TargetStressDecay

#print axioms TargetStressDecay.LocalAction
#print axioms TargetStressDecay.point
#print axioms TargetStressDecay.of_local
