import SplitHalf.Stmt

/-! # The nodes `ScalarOfTurns` and `VectorOfTurns`, by the argument of `Recon.Quarter.currentSpinHalf` -/

noncomputable section

open Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped Kronecker

namespace SplitHalf

theorem scalarOfTurns : ScalarOfTurns := by
  intro T F f ro V hV h
  let S : Subgroup (SL2 × SL2) :=
    { carrier := {g | T.rot g V = V}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change T.rot (a * b) V = V
        rw [map_mul, Module.End.mul_apply, show T.rot b V = V from hb]; exact ha
      inv_mem' := fun {a} ha => by
        have e : T.rot a V = V := ha
        change T.rot a⁻¹ V = V
        conv_lhs => rw [← e]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  obtain ⟨κa, la⟩ := exists_lift (show (3 : Fin 4) ≠ 2 by decide)
  obtain ⟨κb, lb⟩ := exists_lift (show (1 : Fin 4) ≠ 0 by decide)
  obtain ⟨κc, lc⟩ := exists_lift (show (3 : Fin 4) ≠ 0 by decide)
  have ma := h _ _ (by decide) _ la
  have mb := h _ _ (by decide) _ lb
  rw [lift_a la] at ma
  rw [lift_b lb] at mb
  refine gen_top (S := S) (fun z w => ?_) (lift_c lc).1 (lift_c lc).2 (h _ _ (by decide) _ lc)
  have := weight_of_frame f ro hV (l := 0) (r := 0) (by norm_num) (by simpa using ma) (by simpa using mb) z w
  change T.rot _ V = V
  simpa using this

/-! ## The vector -/

/-- The matrix of a vector `V_{b b'}`. -/
def mat2 (g : SL2 × SL2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (g.1⁻¹).1 ⊗ₖ (g.2⁻¹).1

theorem mat2_one : mat2 1 = 1 := by simp [mat2]
theorem mat2_mul (g h : SL2 × SL2) : mat2 (g * h) = mat2 h * mat2 g := by
  simp only [mat2, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.mul_kronecker_mul]

theorem mat2_dg (z w : ℂˣ) (i j) : mat2 (Sl2.dg z, Sl2.dg w) i j = if i = j then ((z ^ sgn i.1 * w ^ sgn i.2 : ℂˣ) : ℂ) else 0 := by
  obtain ⟨b, b'⟩ := i
  obtain ⟨c, c'⟩ := j
  simp only [mat2, Matrix.kronecker_apply, dg_inv, Prod.mk.injEq]
  by_cases h1 : b = c <;> by_cases h2 : b' = c' <;> simp only [h1, h2, if_true, if_false, and_true, and_false, false_and, mul_zero, zero_mul]
  push_cast; ring

/-- `lift_turn`, solved for the axis before the turn. -/
theorem turn_inv {ρ σ : Fin 4} (hn : ρ ≠ σ) {κ : SL2 × SL2} (l : IsLift ρ σ κ) (ν : Fin 4) :
    (κ.1⁻¹).1 * tm (Equiv.swap ρ σ ν + 1) * ((κ.2⁻¹).1)ᵀ = (dirSign σ ν : ℂ) • tm (ν + 1) := by
  have s : (dirSign σ ν : ℂ) * dirSign σ ν = 1 := by exact_mod_cast dirSign_sq σ ν
  have e : tm (Equiv.swap ρ σ ν + 1) = (dirSign σ ν : ℂ) • (κ.1.1 * tm (ν + 1) * κ.2.1ᵀ) := by rw [lift_turn hn l, smul_smul, s, one_smul]
  have i1 : (κ.1⁻¹).1 * κ.1.1 = 1 := by rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  have i2 : κ.2.1ᵀ * ((κ.2⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      transpose_one]
  rw [e, mul_smul_comm, smul_mul_assoc]
  congr 1
  calc _ = ((κ.1⁻¹).1 * κ.1.1) * tm (ν + 1) * (κ.2.1ᵀ * ((κ.2⁻¹).1)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [i1, i2, one_mul, mul_one]

theorem vectorOfTurns : VectorOfTurns := by
  intro T F f ro X hX h
  let v : Fin 2 × Fin 2 → T.L := fun i => T.bi X i.1 i.2
  have sum2 (g : SL2 × SL2) (b b') : ∑ j, mat2 g (b, b') j • v j = ∑ c, ∑ c', ((g.1⁻¹).1 b c * (g.2⁻¹).1 b' c') • T.bi X c c' := by
    simp only [Fintype.sum_prod_type, mat2, Matrix.kronecker_apply, v]
  let S := acts T.rot mat2 mat2_one mat2_mul v
  have quarter (ρ σ : Fin 4) (hn : ρ ≠ σ) {κ} (l : IsLift ρ σ κ) : κ ∈ S := by
    rintro ⟨b, b'⟩
    rw [sum2]
    have r : ∑ c, ∑ c', ((κ.1⁻¹).1 b c * (κ.2⁻¹).1 b' c') • T.bi X c c' = ∑ μ, ((κ.1⁻¹).1 * tm μ * ((κ.2⁻¹).1)ᵀ) b b' • X μ := by
      simp only [Theory.bi, Finset.smul_sum, smul_smul, Matrix.mul_apply, transpose_apply, Finset.sum_smul, Finset.sum_mul, Fin.sum_univ_two,
          Finset.sum_add_distrib]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      module
    rw [r, ← Equiv.sum_comp ((Equiv.swap ρ σ).trans (Equiv.addRight 1))]
    change T.rot κ (∑ μ, tm μ b b' • X μ) = _
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 4)), map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [Equiv.trans_apply, Equiv.coe_addRight]
    rw [turn_inv hn l, map_smul, h ρ σ hn κ l, smul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨κa, la⟩ := exists_lift (show (3 : Fin 4) ≠ 2 by decide)
  obtain ⟨κb, lb⟩ := exists_lift (show (1 : Fin 4) ≠ 0 by decide)
  obtain ⟨κc, lc⟩ := exists_lift (show (3 : Fin 4) ≠ 0 by decide)
  have ma := quarter _ _ (by decide) la
  have mb := quarter _ _ (by decide) lb
  rw [lift_a la] at ma
  rw [lift_b lb] at mb
  have diag (z w : ℂˣ) (i) : ∑ j, mat2 (Sl2.dg z, Sl2.dg w) i j • v j = ((z ^ sgn i.1 * w ^ sgn i.2 : ℂˣ) : ℂ) • v i := by
    simp only [mat2_dg, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have torus (z w) : (Sl2.dg z, Sl2.dg w) ∈ S := fun i => by
    rw [diag]
    refine weight_of_frame f ro (LatticeDag.Charges.bi_mem _ hX _ _) ?_ ?_ ?_ z w
    · obtain ⟨b, b'⟩ := i
      fin_cases b <;> fin_cases b' <;> simp [sgn]
    · rw [ma i, diag, _root_.zpow_add ζ⁻¹]
    · rw [mb i, diag, _root_.zpow_sub, _root_.inv_zpow]
  intro A B b b'
  exact (gen_top (S := S) torus (lift_c lc).1 (lift_c lc).2 (quarter _ _ (by decide) lc) (A, B) (b, b')).trans (sum2 (A, B) b b')

end SplitHalf
#print axioms SplitHalf.scalarOfTurns
#print axioms SplitHalf.vectorOfTurns
