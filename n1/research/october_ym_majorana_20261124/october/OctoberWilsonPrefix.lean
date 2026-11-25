-- SPDX-License-Identifier: Apache-2.0
import YM.Shoot.Reach

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.RG.Shoot

variable {G : Gauge} {a : Levels G} {R : Recipe a} {p N m : ℕ}

/-- The exact Wilson recursion at a finite cutoff uses only its prefix. -/
theorem competes_of_prefix {u v : Trail a p} (steps : Competes R p N m u)
    (same : ∀ i, i ≤ N → v i = u i) : Competes R p N m v := by
  refine ⟨fun i lo hi => ?_,?_,fun i lo hi => ?_⟩
  · rw [same i hi]
    exact steps.prices i lo hi
  · rw [same N le_rfl]
    exact steps.fromTop
  rw [same i hi.le,same (i+1) hi]
  exact steps.persists i lo hi

/-- Every assignment of complete representatives after the cutoff is
    compatible with the same finite Wilson recursion and its physical input. -/
theorem competes_extends_prefix {u : Trail a p} (steps : Competes R p N m u)
    (q : Trail a p) : ∃ v : Trail a p, Competes R p N m v ∧
      (∀ i, i ≤ N → v i = u i) ∧ ∀ i, N < i → v i = q i := by
  let v : Trail a p := fun i => if i ≤ N then u i else q i
  have same (i : ℕ) (hi : i ≤ N) : v i = u i := if_pos hi
  exact ⟨v,competes_of_prefix steps same,same,fun i hi => if_neg (Nat.not_le.mpr hi)⟩

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.competes_of_prefix
#print axioms OctoberRecovery.Sharp.competes_extends_prefix
