import WkDiamond
import WkOrderClaim

/-!
# Charge errors commute with each fixed insertion with the parity twist
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem stable (s : Seed T) (d : LocalWard T)
    {R : ℕ → ℝ} (a : Tendsto R atTop atTop)
    {f : ℕ → Test} {η : ℕ → ℝ → ℂ}
    (b : ∀ n, ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
      (∫ t, η n t) = 1 ∧ Plateau (R n) (f n) (η n)) (α : Fin 2) :
    StableAction T (fun n => T.field (T.J 0 α) (f n) - T.Q α) ∧
    StableAction T (fun n => T.field (T.Jb 0 α) (f n) - T.Qb α) := by
  constructor
  · intro V h c
    filter_upwards [eventually_diamond h c a] with n hn
    obtain ⟨u,v,w,e⟩ := b n
    exact subtract_action (T := T) (d e u v w V h c hn α).1 (s.variation α V h).1
  · intro V h c
    filter_upwards [eventually_diamond h c a] with n hn
    obtain ⟨u,v,w,e⟩ := b n
    exact subtract_action (T := T) (d e u v w V h c hn α).2 (s.variation α V h).2

#print axioms WeakWard.stable
end WeakWard
