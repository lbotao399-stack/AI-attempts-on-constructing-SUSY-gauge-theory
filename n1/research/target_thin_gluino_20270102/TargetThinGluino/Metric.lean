import TargetThinGluino.Torus

/-! The lattice max distance bounds the Euclidean norm of the closest representative with factor two. The choice at a half-period may have either sign. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem coord_le (x y : Lattice N) (μ : Fin 4) :
    ((x-y) μ).valMinAbs.natAbs ≤ distance x y :=
  Finset.le_sup (f := fun ν => ((x-y) ν).valMinAbs.natAbs) (Finset.mem_univ μ)

theorem dist_chain (x z y : Lattice N) :
    distance x y ≤ distance z x + distance z y := by
  apply Finset.sup_le
  intro μ _
  let u := ((z-x) μ).valMinAbs
  let v := ((z-y) μ).valMinAbs
  have h : ((x-y) μ).valMinAbs.natAbs ≤ (-u + v).natAbs := by
    apply ZMod.natAbs_min_of_le_div_two N.val
    · simp only [u, v, Int.cast_add, Int.cast_neg, ZMod.coe_valMinAbs, Pi.sub_apply]
      abel
    · apply ZMod.natAbs_valMinAbs_le
  refine h.trans ((Int.natAbs_add_le _ _).trans ?_)
  rw [Int.natAbs_neg]
  exact Nat.add_le_add (coord_le z x μ) (coord_le z y μ)

theorem norm_pos_le {a : ℝ} (ha : 0 ≤ a) (x y : Lattice N) :
    ‖position a (x-y)‖ ≤ 2 * a * distance x y := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h (μ : Fin 4) : ‖position a (x-y) μ‖ ≤ a * distance x y := by
    change ‖a * (((x-y) μ).valMinAbs : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast coord_le x y μ) ha
  calc
    _ ≤ ∑ _ : Fin 4, (a * distance x y)^2 :=
      Finset.sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) (h μ) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                ring

end
end TargetThinGluino

#print axioms TargetThinGluino.coord_le
#print axioms TargetThinGluino.dist_chain
#print axioms TargetThinGluino.norm_pos_le
