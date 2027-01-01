import TargetCellBounds.Moves
import TargetCellBounds.BoardPrice

/-! The product of cell weights respects shifts and splits exactly into two reflected fills. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

theorem price_shift (ha : Tiling H Ty a) (q : Index) :
    price H w (fun n => a (n + q)) = price H w a := by
  refine Fintype.prod_equiv (Equiv.addRight (reduce H q)) _ _ fun p => ?_
  exact congrArg w (shift_at ha q p)

theorem halves (hw : ∀ μ x, w (ρ μ x) = w x) (H : ℕ) (μ : Fin 4) (a : Index → X)
    (n : Index) :
    w (up H ρ μ a n) * w (dn H ρ μ a n) = w (a n) * w (a (flipCell μ n)) := by
  unfold up dn
  split <;> split
  · omega
  · rw [hw]
  · rw [hw,mul_comm]
  · omega

theorem price_square (ha : Tiling H Ty a) (hw : ∀ μ x, w (ρ μ x) = w x) (μ : Fin 4) :
    price H w (up H ρ μ a) * price H w (dn H ρ μ a) = price H w a ^ 2 := by
  unfold price
  rw [← Finset.prod_mul_distrib,sq]
  simp only [halves hw,Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv (mirror H μ) _ _ fun p => congrArg w (flip_at ha μ p)

end
end TargetReconstruction.Cells
