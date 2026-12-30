import Paper.Marked
import Paper.MinorBound

/-! # Bare large-field bound with ordered sources

Use the actual doubled lattice, the actual massless integral and its Haar
probability measure. No normalized interacting denominator is estimated here.
The set of large plaquettes may depend on the gauge field. -/

namespace Paper.Wilson
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {β δ : ℝ} {c : SU2 → ℝ}

/-- Pointwise on the gauge field, with every massless correlation in the same orientation. -/
theorem word (hc : IsCutoff c) (β : ℝ) (U : GaugeField (N*2)) (cut : Lattice N)
    {r : ℕ} (g : Fin r → Component N) :
    ‖integrand cut (wilsonFamily N β hc) (fun _ => Berezin.insertion g) U‖ ≤
      wilsonWeight β c U := by
  change ‖(wilsonWeight β c U : ℂ) * berezin (gaussian
    (onSpin chargeConj * overlap cut (fermionLinks U)) * Berezin.insertion g)‖ ≤ _
  rw [norm_mul,Complex.norm_of_nonneg (nonnegative hc.nonneg _ U)]
  by_cases z : wilsonWeight β c U=0
  · rw [z,zero_mul]
  have h := (wilsonFamily N β hc).regular U z
  have b := Berezin.massive_bound cut (fermionLinks U) h (m:=0) (by norm_num) g
  rw [massive,zero_smul,zero_add,sub_zero,one_smul] at b
  exact mul_le_of_le_one_right (nonnegative hc.nonneg _ U) b

/-- An arbitrary finite polynomial of ordered words. Every nonzero sample
has at least k bad squares. The coefficient budget is pointwise, so it
can include a disjoint decomposition by the set of bad plaquettes. -/
theorem polynomial {ι : Type} [Fintype ι] (r : ι → ℕ) (g : ∀ i, Fin (r i) → Component N)
    (a : ι → GaugeField (N*2) → ℂ) (ha : ∀ i, Measurable (a i))
    {B : ℝ} (b : 0 ≤ B) (cost : ∀ U, ∑ i, ‖a i U‖ ≤ B)
    (hc : IsCutoff c) (peak : ∀ u, c u ≤ c 1)
    (p : 0 ≤ β) (d : 0 ≤ δ) (k : ℕ)
    (bad : ∀ U, (∃ i, a i U ≠ 0) → ∃ S : Finset (Lattice (N*2) × Fin 4 × Fin 4),
      k ≤ S.card ∧ ∀ z ∈ S, z.2.1 < z.2.2 ∧ δ ≤ size (plaquette U z.1 z.2.1 z.2.2)) :
    Integrable (integrand (opposite N) (wilsonFamily N β hc)
      (fun U => ∑ i, a i U • Berezin.insertion (g i))) (gaugeMeasure (N*2)) ∧
    ‖latticeIntegral β c (fun U => ∑ i, a i U • Berezin.insertion (g i))‖ ≤
      B * (Real.exp (-(β/2*δ^2)*k) * wilsonWeight β c (trivialField (N*2))) := by
  constructor
  · apply integrand_integrable
    refine Tame.sum Finset.univ (fun i => ?_)
    exact Tame.smul (ha i) ⟨B,fun U => (Finset.single_le_sum
      (f:=fun j => ‖a j U‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (cost U)⟩
      (tame_const (X:=GaugeField (N*2)) (Berezin.insertion (g i)))
  unfold latticeIntegral
  refine (norm_integral_le_of_norm_le_const ?_).trans (by rw [probReal_univ,mul_one])
  refine Filter.Eventually.of_forall fun U => ?_
  have t := nonnegative hc.nonneg β (trivialField (N*2))
  by_cases z : ∃ i, a i U ≠ 0
  · obtain ⟨S,n,hS⟩ := bad U z
    have w := marked hc.nonneg peak p d U S hS
    have ex : Real.exp (-(β/2*δ^2)*S.card) ≤ Real.exp (-(β/2*δ^2)*k) := by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr n) (neg_nonpos.mpr (by positivity))
    have t' := w.trans (mul_le_mul_of_nonneg_right ex t)
    apply le_trans _ (mul_le_mul (cost U) t' (nonnegative hc.nonneg _ U) b)
    rw [Finset.mul_sum,map_sum,Finset.mul_sum,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm,norm_mul]
    exact mul_le_mul_of_nonneg_left (word hc β U (opposite N) (g i)) (norm_nonneg _)
  · push Not at z
    simp only [z,zero_smul,Finset.sum_const_zero,mul_zero,map_zero,norm_zero]
    exact mul_nonneg b (mul_nonneg (Real.exp_pos _).le t)

end
end Paper.Wilson
