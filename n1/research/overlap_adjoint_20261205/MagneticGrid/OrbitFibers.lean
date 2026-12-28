import PlaneEnergy

/-!
# Counting the discarded rows by transitivity on all levels
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι : Type} [Fintype ι] {L : ℕ} [NeZero L]

variable (p : Orbit ι L)

def levelSet (p : Orbit ι L) (j : ZMod L) := { i : ι // p.level i = j }
instance (p : Orbit ι L) (j : ZMod L) : Fintype (levelSet p j) :=
  inferInstanceAs (Fintype { i : ι // p.level i = j })

def nextLevel (j : ZMod L) : levelSet p j ≃ levelSet p (j+1) where
  toFun i := ⟨p.forward i.val,by rw [p.step,i.property]⟩
  invFun i := ⟨p.forward.symm i.val,by
    have a := p.step (p.forward.symm i.val)
    rw [Equiv.apply_symm_apply,i.property] at a
    exact (add_right_cancel a).symm⟩
  left_inv i := Subtype.ext (p.forward.symm_apply_apply i.val)
  right_inv i := Subtype.ext (p.forward.apply_symm_apply i.val)

theorem level_card (j : ZMod L) :
    Fintype.card (levelSet p j) = Fintype.card (levelSet p 0) := by
  rw [← ZMod.natCast_zmod_val j]
  generalize j.val = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ,←Fintype.card_congr (nextLevel p (r:ZMod L)),ih]

theorem count_rows : Fintype.card ι = L * Fintype.card (boundary p) := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv p.level)
  rw [←h,Fintype.card_sigma]
  change (∑ j, Fintype.card (levelSet p j)) = L * Fintype.card (levelSet p (lastIndex L))
  simp only [level_card,sum_const,card_univ,ZMod.card,smul_eq_mul]

theorem orbit_rank (h : speed L ≤ 1/16) {m : ℕ} (c : Fintype.card ι = L*m) :
    finrank ℂ (chainSpace p) ≤ m := by
  have b := count_rows p
  rw [c] at b
  exact (chain_dim p h).trans_eq (Nat.eq_of_mul_eq_mul_left (NeZero.pos L) b.symm)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.level_card
#print axioms XuGap.MagneticGrid.count_rows
#print axioms XuGap.MagneticGrid.orbit_rank
