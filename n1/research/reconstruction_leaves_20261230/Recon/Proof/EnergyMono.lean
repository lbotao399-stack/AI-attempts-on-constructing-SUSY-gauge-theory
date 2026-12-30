import Recon.Stmt.Forms
import GoT.Proof.SymbolBound
import GoT.Lib.Energy

/-! # The node `EnergyMono`

The energy is positive, so `‖(1 + H) v‖² = ‖v‖² + 2 ⟪v, H v⟫ + ‖H v‖²` bounds both `‖v‖²` and `‖H v‖²`. The rest is commuting powers. -/

noncomputable section

open scoped InnerProductSpace
open GoT GoT.Theory

namespace Recon

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)

include sp in
theorem energy_nonneg (v : U.smooth) : 0 ≤ (⟪(v : H), (U.P 0 v : H)⟫_ℂ).re := by
  have z (p : E4) : PoincareRep.symbol (0 : Test) p = 0 := by simp [PoincareRep.symbol]
  have := Energy.lower U GoT.Proof.SymbolBound sp le_rfl v 0 (by simpa using Band.smear_sub U 0 0 (v : H))
    (fun p => ⟨0, le_rfl, zero_le_one, by simp [z]⟩) (fun p hp h => absurd hp.1 (not_le.mpr h))
  simpa using this

include sp in
theorem energy_step (v : U.smooth) : ‖(v : H)‖ ≤ ‖((1 + U.P 0) v : H)‖ ∧ ‖(U.P 0 v : H)‖ ≤ ‖((1 + U.P 0) v : H)‖ := by
  have e : ‖((1 + U.P 0) v : H)‖ ^ 2 = ‖(v : H)‖ ^ 2 + 2 * (⟪(v : H), (U.P 0 v : H)⟫_ℂ).re + ‖(U.P 0 v : H)‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) (v : H) (U.P 0 v : H)
  have p := energy_nonneg U sp v
  constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> nlinarith [sq_nonneg ‖(v : H)‖, sq_nonneg ‖(U.P 0 v : H)‖]

include sp in
theorem energy_le (n m : ℕ) (h : n ≤ m) (v : U.smooth) : ‖(((1 + U.P 0) ^ n) v : H)‖ ≤ ‖(((1 + U.P 0) ^ m) v : H)‖ := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [pow_succ', Module.End.mul_apply]; exact ih.trans (energy_step U sp _).1

include sp in
theorem pow_le_energy (i : ℕ) (v : U.smooth) : ‖((U.P 0 ^ i) v : H)‖ ≤ ‖(((1 + U.P 0) ^ i) v : H)‖ := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    have c : Commute (1 + U.P 0) (U.P 0 ^ i) := ((Commute.one_left _).add_left (Commute.refl _)).pow_right i
    rw [pow_succ', Module.End.mul_apply]
    refine (energy_step U sp _).2.trans ?_
    rw [← Module.End.mul_apply, c.eq, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
    exact ih _
end

/-- **The node `EnergyMono`.** -/
theorem energyMono : EnergyMono := by
  intro H _ _ _ U sp i j k v h
  have c : Commute ((1 + U.P 0) ^ k) (U.P 0 ^ i) := ((Commute.one_left _).add_left (Commute.refl _)).pow_pow k i
  change ‖(((1 + U.P 0) ^ k) ((U.P 0 ^ i) v) : H)‖ ≤ ‖(((1 + U.P 0) ^ (k + j)) v : H)‖
  rw [← Module.End.mul_apply, c.eq, Module.End.mul_apply]
  refine (pow_le_energy U sp i _).trans ?_
  rw [← Module.End.mul_apply, ← pow_add]
  exact energy_le U sp _ _ (by omega) v

example : EnergyMono := energyMono

end Recon
