import TargetBilinearContacts.Single

/-! Four real coordinates with the period convention of TargetReconstruction.wrapped. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology
noncomputable section
abbrev Cell := Fin 4 → ℤ
variable {d : ℝ}
def move (d : ℝ) (m : Cell) : Space :=
  d • (WithLp.toLp 2 (fun μ => (m μ : ℝ)) : Space)

theorem move_apply (m : Cell) (j : Fin 4) : move d m j = d * (m j : ℝ) := rfl

theorem move_sum (m n : Cell) : move d (m+n) = move d m + move d n := by
  ext j
  change d * ((m j + n j : ℤ) : ℝ) = d * (m j : ℝ) + d * (n j : ℝ)
  rw [Int.cast_add,mul_add]

theorem cover (hd : 0 < d) (x : Space) : ∃ m : Cell, ‖x + move d m‖ ≤ 2*d := by
  let m : Cell := fun i => -⌊x i/d⌋
  have k (i : Fin 4) : ‖(x + move d m) i‖ ≤ d := by
    have e := (le_div_iff₀ hd).mp (Int.floor_le (x i/d))
    have f := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x i/d))
    change ‖x i + d * ((-⌊x i/d⌋ : ℤ) : ℝ)‖ ≤ d
    rw [Real.norm_eq_abs, Int.cast_neg, abs_le]
    constructor <;> linarith
  refine ⟨m,?_⟩
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => pow_le_pow_left₀ (norm_nonneg _) (k i) 2)
  norm_num
  linarith

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.Cell
#print axioms TargetBilinearContacts.move
#print axioms TargetBilinearContacts.move_apply
#print axioms TargetBilinearContacts.move_sum
#print axioms TargetBilinearContacts.cover
