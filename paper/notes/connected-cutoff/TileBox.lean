import VacuumTile

/-! # Finite counting and integer spatial translations -/
set_option autoImplicit false
namespace Paper
noncomputable section

theorem tileBox_card (n : ℕ) : (tileBox n).card = (2*n+1)^3 := by
  have h : ((n:ℤ)+1+(n:ℤ)).toNat = 2*n+1 := by omega
  simp [tileBox, Pi.card_Icc, Int.card_Icc, h]

theorem mem_tileBox {i : Tile} {n : ℕ} : i ∈ tileBox n ↔ ∀ j, |tilePoint i j| ≤ (n:ℝ) := by
  rw [tileBox, Finset.mem_Icc]
  simp only [Pi.le_def, tilePoint, abs_le, forall_and]
  norm_cast

theorem mem_tileBox_norm {i : Tile} {n : ℕ} : i ∈ tileBox n ↔ ‖tilePoint i‖ ≤ (n:ℝ) := by
  simp [mem_tileBox, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]

@[simp] theorem tileSite_time (i : Tile) : tileSite i 3 = 0 := by
  change (Fin.snoc (tilePoint i) (0 : ℝ) : Fin 4 → ℝ) (Fin.last 3) = 0
  exact Fin.snoc_last _ _

@[simp] theorem tileSite_space (i : Tile) (k : Fin 3) :
    tileSite i k.castSucc = tilePoint i k := by
  simp [tileSite]

@[simp] theorem tilePoint_add (i j : Tile) : tilePoint (i+j) = tilePoint i + tilePoint j := by
  ext
  simp [tilePoint]

@[simp] theorem tilePoint_sub (i j : Tile) : tilePoint (i-j) = tilePoint i - tilePoint j := by
  ext
  simp [tilePoint]

@[simp] theorem tileSite_add (i j : Tile) : tileSite (i+j) = tileSite i + tileSite j := by
  ext k
  refine Fin.lastCases ?_ (fun a => ?_) k
  · change tileSite (i+j) 3 = (tileSite i + tileSite j) 3
    simp
  · simp

@[simp] theorem tileSite_sub (i j : Tile) : tileSite (i-j) = tileSite i - tileSite j := by
  ext k
  refine Fin.lastCases ?_ (fun a => ?_) k
  · change tileSite (i-j) 3 = (tileSite i - tileSite j) 3
    simp
  · simp

end
end Paper
