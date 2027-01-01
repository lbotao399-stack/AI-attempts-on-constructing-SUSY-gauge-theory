import ChargeLimit.ForestCell

/-! Move a two-link product back to its prescribed coarse path inside a single cell. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

variable {L : G → ℝ}

lemma Length.pair_step (h : Length L) (hf : Fixed U) (x : Lattice N)
    (hi : b i = false) (hj : Branch b j) :
    L (pair U (node x (Whitney.hi b j)) i * (coarse U (x,i))⁻¹) ≤
      L (pair U (node x b) i * (coarse U (x,i))⁻¹) + price L U x i j := by
  rw [← Whitney.step_lo x hj.low]
  apply (h.step _ _ _).trans
  refine add_le_add le_rfl ((h.rectangle_le i j (hf x b j hj) ?_).trans
    (two_price L U x i j hi))
  rw [← Whitney.double]
  exact hf _ b j hj

theorem Length.pair_bound (h : Length L) (hf : Fixed U) (x : Lattice N) {b : Bit}
    (hi : b i = false) :
    L (pair U (node x b) i * (coarse U (x,i))⁻¹) ≤ travel L U x i b := by
  by_cases hb : b = root
  · rw [hb,Whitney.at_root,coarse,mul_inv_cancel,h.unit]
    exact travel_nonneg _ _ _ _ _
  have hn : i ≠ top b hb := fun he => by
    rw [he,top_on hb] at hi
    contradiction
  have hz : lo b (top b hb) i = false := (lo_ne hn b).trans hi
  have hs := h.pair_step hf x hz (top_branch hb)
  rw [hi_lo (top_on hb)] at hs
  exact hs.trans ((add_le_add (h.pair_bound hf x hz) le_rfl).trans_eq
    (extend L U x i (top_on hb)))
termination_by (active b).card
decreasing_by exact smaller hb

end ChargeLimit.Forest
