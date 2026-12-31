import XuGap.SpinPolynomial

/-!
# A fixed finite set of extremal components on any open set

The two dimensions are one more than twice the respective spins.
The mixed monomials are coordinates in the symmetric power bases.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

open scoped ComplexConjugate

variable {m n : ℕ}

abbrev SpinSlots (m n : ℕ) := Fin m × Fin n → ℂ

def extremal (m n : ℕ) (z : ℂ) : SpinSlots m n :=
  fun i => z^i.1.val * (conj z)^i.2.val

theorem spin_evaluation (L : SpinSlots m n →ₗ[ℂ] ℂ) (z : ℂ) :
    L (extremal m n z) = spinPolynomial
      (fun i j => L ((Pi.basisFun ℂ (Fin m × Fin n)) (i,j))) z (conj z) := by
  have h := congrArg L ((Pi.basisFun ℂ (Fin m × Fin n)).sum_repr (extremal m n z))
  rw [← h,map_sum,Fintype.sum_prod_type]
  unfold spinPolynomial
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Pi.basisFun_repr,smul_eq_mul]
  unfold extremal
  ring

theorem extremal_span (m n : ℕ) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    Submodule.span ℂ (extremal m n '' U) = ⊤ := by
  by_contra h
  obtain ⟨L,hl,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have he (z : ℂ) (hz : z ∈ U) : L (extremal m n z) = 0 :=
    hk (Submodule.subset_span (Set.mem_image_of_mem _ hz))
  simp_rw [spin_evaluation] at he
  apply hl
  apply (Pi.basisFun ℂ (Fin m × Fin n)).ext
  rintro ⟨i,j⟩
  exact spin_coefficients ho hu he i j

theorem extremal_finite (m n : ℕ) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ z : Fin (m*n) → ℂ, (∀ i, z i ∈ U) ∧
      ∀ X : SpinSlots m n, ∃ c : Fin (m*n) → ℂ, ∑ i, c i • extremal m n (z i) = X := by
  have h := Submodule.exists_fun_fin_finrank_span_eq ℂ (extremal m n '' U)
  rw [extremal_span m n ho hu] at h
  have e : Module.finrank ℂ (↥(⊤ : Submodule ℂ (SpinSlots m n))) = m*n := by
    simp [SpinSlots]
  rw [e] at h
  obtain ⟨f,hf,hs,_⟩ := h
  choose z hz he using hf
  refine ⟨z,hz,fun X => ?_⟩
  simp_rw [he]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rw [hs]; exact Submodule.mem_top)

theorem extremal_estimate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {ι : Type*} [Fintype ι] {z : ι → ℂ} {c : ι → ℂ} {X : SpinSlots m n}
    (hc : ∑ i, c i • extremal m n (z i) = X) (T : SpinSlots m n →ₗ[ℂ] Y)
    {K : ι → ℝ} {M : ℝ} (hb : ∀ i, ‖T (extremal m n (z i))‖ ≤ K i * M) :
    ‖T X‖ ≤ (∑ i, ‖c i‖ * K i)*M := by
  rw [← hc,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)

end XuGap
