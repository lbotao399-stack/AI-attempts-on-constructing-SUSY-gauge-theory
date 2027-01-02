import PhysicalKeys.Receiver

/-! Agreement of every entry after embedding a fixed word in the full key set. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

theorem short_lift (i : Fin n) (r : localLabel A C k key i) :
    shortTag A C k (liftLabel A C k key i r) =
      shortTag (restrictOpen A key) (restrictPair C key) k r := by
  rcases r with r | (p | q) <;> rfl

theorem open_lift [DecidableEq Y] (x : Ω) (i : Fin n) (y : Y) (r : localLabel A C k key i) :
    openRead A C k x (key i) y (liftLabel A C k key i r) =
      openRead (restrictOpen A key) (restrictPair C key) k x i y r := by
  rcases r with r | (p | q) <;> rfl

theorem pair_lift (x : Ω) (i j : Fin n) (r : localLabel A C k key i)
    (s : localLabel A C k key j) :
    pairRead A C k x (key i) (key j) (liftLabel A C k key i r) (liftLabel A C k key j s) =
      pairRead (restrictOpen A key) (restrictPair C key) k x i j r s := by
  rcases r with r | (p | ⟨u,q⟩)
  · change (if shortTag A C k (liftLabel A C k key j s) = some r then _ else _) = _
    rw [short_lift]
    rfl
  · rfl
  · simp only [pairRead,liftLabel,Sum.map_inr,Sum.elim_inr,liftSend]
    exact if_congr (and_congr key.injective.eq_iff (iff_of_eq
      (congrArg (· = some 0) (short_lift A C k key j s)))) rfl rfl

theorem fee_lift (χ : ℝ) (i : Fin n) (r : localLabel A C k key i) :
    fee A C k χ (liftLabel A C k key i r) =
      fee (restrictOpen A key) (restrictPair C key) k χ r := by
  rcases r with r | (p | q) <;> rfl

theorem charge_lift (s q h χ : ℝ) (i : Fin n) (r : localLabel A C k key i) :
    charge A C k s q h χ (liftLabel A C k key i r) =
      charge (restrictOpen A key) (restrictPair C key) k s q h χ r := by
  rcases r with r | (p | q) <;> rfl

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.short_lift
#print axioms XuGap.PhysicalKeys.open_lift
#print axioms XuGap.PhysicalKeys.pair_lift
#print axioms XuGap.PhysicalKeys.fee_lift
#print axioms XuGap.PhysicalKeys.charge_lift
