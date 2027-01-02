import Paper.PositiveCutoff

/-! # Cost of prescribed large plaquettes in the literal Wilson weight

Each square occurs once, with the first axis less than the second.
The comparison keeps the same cutoff and all unmarked plaquettes.
It applies to a subset chosen by any rule at the given configuration.
The bound with the trivial field needs a cutoff maximal at the identity. -/

namespace Paper.Wilson
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

lemma trace_loss (g : SU2) : (trace g.val).re=2-size g^2 := by
  have b : ∀ i, ‖g.val i i‖ ≤ 1 := fun i =>
    entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
  have u : (trace g.val).re ≤ 2 := by
    rw [trace_fin_two,add_re]
    linarith [(re_le_norm (g.val 0 0)).trans (b 0),(re_le_norm (g.val 1 1)).trans (b 1)]
  rw [size,size_trace,abs_of_nonneg (sub_nonneg.mpr u)]
  ring

/-- This hypothesis on the cutoff follows from positive type. -/
theorem collar_max (r : ℝ) (g : SU2) : collar r g ≤ collar r 1 := by
  let u : Fin 2 → SU2 := ![1,g]
  have a := collar_positive r u ![1,-1]
  have h : collar r g⁻¹=collar r g := by
    have e := collar_gram r g 1
    rw [mul_one] at e
    have f := collar_gram r 1 g
    rw [inv_one,one_mul] at f
    rw [e,f]
    simp only [inv_one,one_mul]
    congr 1
    funext x
    exact mul_comm _ _
  have s := (Complex.le_def.mp a).1
  simp [Fin.sum_univ_two,u,h] at s
  linarith

variable {M : ℕ+} {β δ : ℝ} {c : SU2 → ℝ}

theorem nonnegative (hc : ∀ g, 0 ≤ c g) (β : ℝ) (U : GaugeField M) :
    0 ≤ wilsonWeight β c U := by
  apply Finset.prod_nonneg
  intro p _
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (hc _)
  · exact zero_le_one

/-- The exact cost per marked square is β δ²/2 in the exponent. -/
theorem marked (hc : ∀ g, 0 ≤ c g) (peak : ∀ g, c g ≤ c 1)
    (p : 0 ≤ β) (d : 0 ≤ δ) (U : GaugeField M)
    (S : Finset (Lattice M × Fin 4 × Fin 4))
    (bad : ∀ z ∈ S, z.2.1 < z.2.2 ∧ δ ≤ size (plaquette U z.1 z.2.1 z.2.2)) :
    wilsonWeight β c U ≤
      Real.exp (-(β/2*δ^2)*S.card) * wilsonWeight β c (trivialField M) := by
  have one : (trace (1 : SU2).val).re=2 := by
    change (trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re=2
    rw [trace_one]; norm_num
  have e : Real.exp (-(β/2*δ^2)*S.card) =
      ∏ z : Lattice M × Fin 4 × Fin 4, if z ∈ S then Real.exp (-(β/2*δ^2)) else 1 := by
    rw [mul_comm,Real.exp_nat_mul,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  rw [e,wilsonWeight,wilsonWeight,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro z _
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (hc _)
    · exact zero_le_one
  intro z _
  rw [plaquette_trivial,one,trace_loss]
  by_cases hz : z ∈ S
  · obtain ⟨i,j⟩ := bad z hz
    rw [if_pos hz,if_pos i,if_pos i,← mul_assoc,← Real.exp_add]
    apply mul_le_mul _ (peak _) (hc _) (Real.exp_pos _).le
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d j 2) p]
  · rw [if_neg hz,one_mul]
    split_ifs
    · apply mul_le_mul _ (peak _) (hc _) (Real.exp_pos _).le
      rw [Real.exp_le_exp]
      nlinarith [mul_nonneg p (sq_nonneg (size (plaquette U z.1 z.2.1 z.2.2)))]
    · exact le_rfl

end
end Paper.Wilson
