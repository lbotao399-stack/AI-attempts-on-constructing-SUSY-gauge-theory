import PairSpin

/-! # Exact Pauli coefficients and the physical two-strength insertion -/
namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N : ℕ+}

/-- Parseval with the scalar part retained, in the normalization of
`Paper.fieldStrength`. -/
theorem fieldStrength_parseval (V : GaugeField (N*2)) (x : Lattice N) (ρ σ : Fin 4) :
    (∑ i, ‖fieldStrength V x ρ σ i‖^2) +
      ‖trace (plaquette V (fineSite x) ρ σ).val‖^2 / 4 = 1 := by
  let g := plaquette V (fineSite x) ρ σ
  have hunit := mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g.property).1
  have hrow (i : Fin 2) : ‖g.val i 0‖^2 + ‖g.val i 1‖^2 = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i i) hunit
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, Matrix.one_apply_eq] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  have h₀ : trace (pauli 0 * g.val) = g.val 1 0 + g.val 0 1 := by
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [pauli]
  have h₁ : trace (pauli 1 * g.val) = -Complex.I * (g.val 1 0 - g.val 0 1) := by
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [pauli]
    ring
  have h₂ : trace (pauli 2 * g.val) = g.val 0 0 - g.val 1 1 := by
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [pauli, sub_eq_add_neg]
  change (∑ i, ‖trace (pauli i * g.val) / (2 * Complex.I)‖^2) + ‖trace g.val‖^2 / 4 = 1
  rw [Fin.sum_univ_three, h₀, h₁, h₂, trace_fin_two]
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_one, Complex.norm_two]
  linarith only [parallelogram_law_with_norm ℂ (g.val 1 0) (g.val 0 1),
    parallelogram_law_with_norm ℂ (g.val 0 0) (g.val 1 1), hrow 0, hrow 1]

theorem fieldStrength_sq_sum (V : GaugeField (N*2)) (x : Lattice N) (ρ σ : Fin 4) :
    (∑ i, ‖fieldStrength V x ρ σ i‖^2) ≤ 1 := by
  exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 4))).trans
    (fieldStrength_parseval V x ρ σ).le

theorem fieldStrength_contract (V : GaugeField (N*2)) (x : Lattice N)
    (ρ σ : Fin 4) (z : Fin 3 → ℂ) :
    ‖∑ i, fieldStrength V x ρ σ i * z i‖^2 ≤ ∑ i, ‖z i‖^2 := by
  have h := norm_sum_le (Finset.univ : Finset (Fin 3)) (fun i => fieldStrength V x ρ σ i * z i)
  simp only [norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖fieldStrength V x ρ σ i‖)
    (fun i => ‖z i‖)).trans ?_
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) (fieldStrength_sq_sum V x ρ σ)

variable (cut : Lattice N) (V : GaugeField (N*2))
    (x y : Lattice N) (ρ σ α τ υ β : Fin 4)

theorem physical_strength_product :
    amplitude cut (fermionLinks V)
      (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ β)) =
      ∑ i, fieldStrength V x ρ σ i *
        ∑ j, fieldStrength V y τ υ j *
          amplitude cut (fermionLinks V) (gen (x,α,i) * gen (y,β,j)) := by
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks V)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  change f (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ β)) =
      ∑ i, fieldStrength V x ρ σ i *
        ∑ j, fieldStrength V y τ υ j * f (gen (x,α,i) * gen (y,β,j))
  have hg (p : Component N) : gluino p = gen p := rfl
  simp only [latticeField, hg, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, mul_assoc]
  exact Finset.sum_comm


theorem physical_strength_contract :
    ‖amplitude cut (fermionLinks V)
      (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ β))‖^2 ≤
      ∑ i, ∑ j, ‖amplitude cut (fermionLinks V) (gen (x,α,i) * gen (y,β,j))‖^2 := by
  rw [physical_strength_product]
  apply (fieldStrength_contract V x ρ σ _).trans
  exact Finset.sum_le_sum fun i _ => fieldStrength_contract V y τ υ _

theorem physical_strength_bound (hu : Regular (fermionLinks V)) (hxy : x ≠ y)
    (B : ((Lattice N × Bool) × Fin 3) → ((Lattice N × Bool) × Fin 3) → ℝ)
    (hB : ∀ p q, p.1.1 ≠ q.1.1 →
      ‖amplitude cut (fermionLinks V) (gen (colourLeft p) * gen (colourLeft q))‖^2 +
        ‖amplitude cut (fermionLinks V) (gen (colourLeft p) * gen (colourRight q))‖^2 ≤ B p q) :
    ‖amplitude cut (fermionLinks V)
      (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ β))‖^2 ≤
      ∑ i, ∑ j, B ((x, decide (α.val < 2)),i) ((y, decide (β.val < 2)),j) := by
  refine (physical_strength_contract cut V x y ρ σ α τ υ β).trans ?_
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    physical_spin_bound cut (fermionLinks V) hu B hB x y hxy α β i j

end
end Paper.Occupied
