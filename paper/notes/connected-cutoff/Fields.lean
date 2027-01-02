import TargetHeat
import Paper.Tame

/-! # Uniformity over all words of the target fields at a fixed cutoff -/

namespace Paper.Reflection
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

private lemma letter_continuous (x : Lattice N) (f : Field) (L : Grassmann N →ₗ[ℂ] ℂ) :
    Continuous fun U => L (latticeField x U f) := by
  cases f with
  | bilinear b => simp only [latticeField]; exact continuous_const
  | strength ρ σ α =>
    simp only [latticeField, map_sum, map_smul, smul_eq_mul]
    refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ continuous_const
    have p : Continuous fun U : GaugeField (N*2) => plaquette U (fineSite x) ρ σ := by
      unfold plaquette
      fun_prop
    exact (Continuous.matrix_trace (continuous_const.mul
      (continuous_subtype_val.comp p))).div_const _

lemma column_continuous {k : ℕ}
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (L : Grassmann N →ₗ[ℂ] ℂ) :
    Continuous fun U => L
      (List.ofFn fun j => ∑ a, Z (l j) a • latticeField (x j) U a).prod := by
  induction k generalizing L with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; exact continuous_const
  | succ k ih =>
    let b := Module.finBasis ℂ (Grassmann N)
    let F := fun U => ∑ a, Z (l 0) a • latticeField (x 0) U a
    let G := fun U => (List.ofFn fun j : Fin k =>
      ∑ a, Z (l j.succ) a • latticeField (x j.succ) U a).prod
    have lin (U) : L (F U * G U) =
        ∑ i, b.coord i (F U) * L (b i * G U) := by
      conv_lhs => rw [← b.sum_repr (F U)]
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
      rfl
    simp only [List.ofFn_succ, List.prod_cons]
    change Continuous fun U => L (F U * G U)
    simp_rw [lin]
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · simp only [F, map_sum, map_smul, smul_eq_mul]
      exact continuous_finsetSum _ fun a _ => continuous_const.mul (letter_continuous (x 0) a (b.coord i))
    · exact ih (fun j => x j.succ) (fun j => l j.succ) (L.comp (LinearMap.mulLeft ℂ (b i)))

/-- A common finite-cutoff modulus for every site tuple, including tuples on
partial diagonals, for the full field mixing and the ordered insertion in
`Paper.latticeCorrelation`. No restriction on parity is needed. -/
theorem fine_field_bound (N : ℕ+)
    {k : ℕ} (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Fin k → Lattice N) (cut : Lattice N) (U : GaugeField (N*2)),
      Regular (fermionLinks U) → ∀ u m : ℝ, 0 ≤ u → |m| ≤ 1 →
      let F := (List.ofFn fun j => ∑ a, Z (l j) a • latticeField (x j) U a).prod
      let B := (m:ℂ) • (1 : FieldOp N) + (1/2:ℝ) • (1 + onSpin gammaFive *
        cfc (fun t : ℝ => Real.tanh (u*t/2)) (hermitianWilson cut (fermionLinks U)))
      ‖berezin (gaussian (onSpin chargeConj * B) * F) -
        berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U)) * F)‖ ≤
          K * (|m| + Real.exp (-u * Real.sqrt (1/2))) := by
  let F := fun (x : Fin k → Lattice N) (U : GaugeField (N*2)) =>
    (List.ofFn fun j => ∑ a, Z (l j) a • latticeField (x j) U a).prod
  have hc (x) (L : Grassmann N →ₗ[ℂ] ℂ) : ∃ C : ℝ, ∀ U, ‖L (F x U)‖ ≤ C := by
    have h : Continuous fun U => L (F x U) := by
      exact column_continuous x l Z L
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
    exact ⟨C, fun U => hC U (Set.mem_univ U)⟩
  choose K hK H using fun x => fine_word_bound (F x) (hc x)
  refine ⟨∑ x, K x, Finset.sum_nonneg fun x _ => hK x, ?_⟩
  intro x cut U hr u m hu hm
  exact (H x cut U hr u m hu hm).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ x)) (by positivity))

end Paper.Reflection
