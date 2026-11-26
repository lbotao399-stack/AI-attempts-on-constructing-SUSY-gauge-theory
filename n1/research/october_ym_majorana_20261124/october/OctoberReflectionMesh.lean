-- SPDX-License-Identifier: Apache-2.0
import YM.Lattice.Scale
import Mathlib.Data.Nat.Find

set_option autoImplicit false
namespace OctoberRecovery
open Filter YM

/-- Select actual October meshes below any diverging side allowance.
    All selected tori have bond reflections in opposite tile interfaces. -/
theorem reflection_mesh (S : Schedule) (p : ℕ) (allowance : ℕ → ℕ)
    (ha : Tendsto allowance atTop atTop) :
    ∃ level : ℕ → ℕ, (∀ n, level n ≤ n) ∧ Tendsto level atTop atTop ∧
      Tendsto (fun n => (S.side (level n) p).val) atTop atTop ∧
      (∀ᶠ n in atTop, (S.side (level n) p).val ≤ allowance n) ∧
      (∀ n, 4 ∣ (S.side (level n) p).val ∧
        (S.side (level n) p).val ∣ (S.side n p).val) := by
  let level (n : ℕ) := Nat.findGreatest (fun k => (S.side k p).val ≤ allowance n) n
  have below (n : ℕ) : level n ≤ n := Nat.findGreatest_le _
  have diverges : Tendsto level atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k, ha.eventually_ge_atTop (S.side k p).val] with n hn hside
    exact Nat.le_findGreatest hn hside
  have sides : StrictMono (fun k => (S.side k p).val) := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (S.den_strict hij) (S.period p).property
  refine ⟨level, below, diverges, sides.tendsto_atTop.comp diverges, ?_, ?_⟩
  · filter_upwards [ha.eventually_ge_atTop (S.side 0 p).val] with n hn
    exact Nat.findGreatest_spec (P := fun k => (S.side k p).val ≤ allowance n) (Nat.zero_le n) hn
  · intro n
    refine ⟨S.side_four _ _, (S.toDepth (below n) p).count.val, ?_⟩
    exact (S.toDepth (below n) p).exact_size

#print axioms reflection_mesh
end OctoberRecovery
