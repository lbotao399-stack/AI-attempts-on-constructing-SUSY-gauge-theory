import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Bases
import Mathlib.Tactic

noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace XuGap

/-- Finite quadratic read of the actual central-localized word Gram. -/
def actualCentralWordQuadratic851 {I : Type*}
    (G : I → ℕ → ℕ → ℂ) (l : I) (n : ℕ) (c : Fin n → ℂ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, star (c i) * G l i j * c j).re

theorem actualCentralWordQuadratic_continuous851 {I : Type*}
    (G : I → ℕ → ℕ → ℂ) (l : I) (n : ℕ) :
    Continuous (actualCentralWordQuadratic851 G l n) := by
  unfold actualCentralWordQuadratic851
  fun_prop

/-- Bind the actual Radon–Nikodym pair read to the localized word norm.
Only the original pair-by-pair central spectral projection identity
and the pair integrability are supplied. The full finite quadratic
integrability and localized equality are derived here. -/
theorem actualCentralWordQuadraticFromPairs851
    {I H : Type*} [MeasurableSpace I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (μ : Measure I) (G : I → ℕ → ℕ → ℂ)
    (project : Set I → H →L[ℂ] H) (word : ℕ → H)
    (hInt : ∀ i j, Integrable (fun l => G l i j) μ)
    (hPair : ∀ i j B, MeasurableSet B →
      (∫ l in B, G l i j ∂μ) =
        ⟪project B (word i),project B (word j)⟫_ℂ)
    (n : ℕ) (c : Fin n → ℂ) :
    Integrable (fun l => actualCentralWordQuadratic851 G l n c) μ ∧
      ∀ B, MeasurableSet B →
        (∫ l in B, actualCentralWordQuadratic851 G l n c ∂μ) =
          ‖project B (∑ i : Fin n, c i • word i)‖ ^ 2 := by
  have hTerm (i j : Fin n) :
      Integrable (fun l => star (c i) * G l i j * c j) μ :=
    ((hInt i j).const_mul _).mul_const _
  have hSum : Integrable (fun l => ∑ i : Fin n, ∑ j : Fin n,
      star (c i) * G l i j * c j) μ :=
    integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hTerm i j))
  constructor
  · exact hSum.re
  · intro B hB
    have hComplex : (∫ l in B, ∑ i : Fin n, ∑ j : Fin n,
        star (c i) * G l i j * c j ∂μ) =
        ⟪project B (∑ i : Fin n, c i • word i),
          project B (∑ j : Fin n, c j • word j)⟫_ℂ := by
      rw [integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => (hTerm i j).restrict))]
      simp only [map_sum, map_smul]
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => (hTerm i j).restrict), inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_mul_const, integral_const_mul, hPair i j B hB]
      rw [inner_smul_left, inner_smul_right]
      simp only [starRingEnd_apply]
      ring
    change (∫ l in B, RCLike.re (∑ i : Fin n, ∑ j : Fin n,
      star (c i) * G l i j * c j) ∂μ) = _
    rw [integral_re hSum.restrict, hComplex, norm_sq_eq_re_inner (𝕜 := ℂ)]

#print axioms XuGap.actualCentralWordQuadraticFromPairs851

/-- The real quadratic read of the actual central-localized Gram is
positive on one common conull set for every finite word combination.
The supplied set-integral identity is exactly the squared norm of the
physical word after its central spectral projection. -/
theorem actualCentralWordGramPositiveAE851
    {I H : Type*} [MeasurableSpace I] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (μ : Measure I) (G : I → ℕ → ℕ → ℂ)
    (project : Set I → H →L[ℂ] H) (word : ℕ → H)
    (hInt : ∀ n c, Integrable (fun l => actualCentralWordQuadratic851 G l n c) μ)
    (hLocal : ∀ n c B, MeasurableSet B →
      (∫ l in B, actualCentralWordQuadratic851 G l n c ∂μ) =
        ‖project B (∑ i : Fin n, c i • word i)‖ ^ 2) :
    ∀ᵐ l ∂μ, ∀ n c, 0 ≤ actualCentralWordQuadratic851 G l n c := by
  have one (n k : ℕ) :
      ∀ᵐ l ∂μ, 0 ≤ actualCentralWordQuadratic851 G l n
        (denseSeq (Fin n → ℂ) k) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (hInt n _)
    intro B hB _
    rw [hLocal n _ B hB]
    positivity
  have all : ∀ᵐ l ∂μ, ∀ n k, 0 ≤ actualCentralWordQuadratic851 G l n
      (denseSeq (Fin n → ℂ) k) :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (one n))
  filter_upwards [all] with l hl
  intro n c
  have hclosed : IsClosed {x : Fin n → ℂ |
      0 ≤ actualCentralWordQuadratic851 G l n x} :=
    isClosed_le continuous_const (actualCentralWordQuadratic_continuous851 G l n)
  have hsubset : Set.range (denseSeq (Fin n → ℂ)) ⊆
      {x | 0 ≤ actualCentralWordQuadratic851 G l n x} := by
    rintro x ⟨k,rfl⟩
    exact hl n k
  have h := closure_minimal hsubset hclosed
  rw [(denseRange_denseSeq (Fin n → ℂ)).closure_eq] at h
  exact h (Set.mem_univ c)

/-- A genuine bounded operator T that commutes the original centre
inherits its global op-norm on the same measurable Gram quotient.
The two localized identities are for the actual word and T-word;
no independent fibre operator or covariance bound is assumed. -/
theorem actualCentralWordOperatorBoundAE851
    {I H : Type*} [MeasurableSpace I] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (μ : Measure I) (G GT : I → ℕ → ℕ → ℂ)
    (project : Set I → H →L[ℂ] H) (word : ℕ → H) (T : H →L[ℂ] H)
    (hComm : ∀ B v, project B (T v) = T (project B v))
    (hInt : ∀ n c, Integrable (fun l => actualCentralWordQuadratic851 G l n c) μ)
    (hIntT : ∀ n c, Integrable (fun l => actualCentralWordQuadratic851 GT l n c) μ)
    (hLocal : ∀ n c B, MeasurableSet B →
      (∫ l in B, actualCentralWordQuadratic851 G l n c ∂μ) =
        ‖project B (∑ i : Fin n, c i • word i)‖ ^ 2)
    (hLocalT : ∀ n c B, MeasurableSet B →
      (∫ l in B, actualCentralWordQuadratic851 GT l n c ∂μ) =
        ‖project B (∑ i : Fin n, c i • T (word i))‖ ^ 2) :
    ∀ᵐ l ∂μ, ∀ n c, actualCentralWordQuadratic851 GT l n c ≤
      ‖T‖ ^ 2 * actualCentralWordQuadratic851 G l n c := by
  have one (n k : ℕ) :
      ∀ᵐ l ∂μ, actualCentralWordQuadratic851 GT l n
        (denseSeq (Fin n → ℂ) k) ≤ ‖T‖ ^ 2 *
        actualCentralWordQuadratic851 G l n (denseSeq (Fin n → ℂ) k) := by
    let c := denseSeq (Fin n → ℂ) k
    apply ae_le_of_forall_setIntegral_le (hIntT n c) ((hInt n c).const_mul _)
    intro B hB _
    rw [integral_const_mul, hLocal n c B hB, hLocalT n c B hB]
    have ht : (∑ i : Fin n, c i • T (word i)) =
        T (∑ i : Fin n, c i • word i) := by simp
    rw [ht, hComm]
    have hn := T.le_opNorm (project B (∑ i : Fin n, c i • word i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow _ _ _)
  have all : ∀ᵐ l ∂μ, ∀ n k, actualCentralWordQuadratic851 GT l n
      (denseSeq (Fin n → ℂ) k) ≤ ‖T‖ ^ 2 *
      actualCentralWordQuadratic851 G l n (denseSeq (Fin n → ℂ) k) :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (one n))
  filter_upwards [all] with l hl
  intro n c
  have hclosed : IsClosed {x : Fin n → ℂ |
      actualCentralWordQuadratic851 GT l n x ≤
        ‖T‖ ^ 2 * actualCentralWordQuadratic851 G l n x} :=
    isClosed_le (actualCentralWordQuadratic_continuous851 GT l n)
      (continuous_const.mul (actualCentralWordQuadratic_continuous851 G l n))
  have hsubset : Set.range (denseSeq (Fin n → ℂ)) ⊆
      {x | actualCentralWordQuadratic851 GT l n x ≤
        ‖T‖ ^ 2 * actualCentralWordQuadratic851 G l n x} := by
    rintro x ⟨k,rfl⟩
    exact hl n k
  have h := closure_minimal hsubset hclosed
  rw [(denseRange_denseSeq (Fin n → ℂ)).closure_eq] at h
  exact h (Set.mem_univ c)

#print axioms XuGap.actualCentralWordOperatorBoundAE851

#print axioms XuGap.actualCentralWordQuadratic_continuous851
#print axioms XuGap.actualCentralWordGramPositiveAE851
end XuGap
