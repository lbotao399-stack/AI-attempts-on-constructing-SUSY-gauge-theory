import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete samples and estimates for each fixed tuple of tests
-/

noncomputable section
namespace SectorGap.PeriodBaire
open Filter Topology Function

variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Factor through the finitely many values of the tests and their
derivatives seen at a cutoff. The section need not be continuous.
Only the multilinear polynomial on the finite array has to be. -/
theorem factor [TopologicalSpace E] {S : Type} [Fintype S]
    (mc : ∀ G : MultilinearMap ℂ (fun _ : Fin k => S → ℂ) ℂ, Continuous G)
    (F : MultilinearMap ℂ (fun _ : Fin k => E) ℂ)
    (a : E →ₗ[ℂ] S → ℂ) (ha : Continuous a)
    (same : ∀ f g, (∀ j, a (f j) = a (g j)) → F f = F g) :
    Continuous F := by
  obtain ⟨b, hb⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨c, hc⟩ := b.exists_extend
  have right (x : E) : a (c (a x)) = a x := by
    have r : c (a x) = b (a.rangeRestrict x) := LinearMap.congr_fun hc (a.rangeRestrict x)
    rw [r]
    exact congrArg Subtype.val (LinearMap.congr_fun hb (a.rangeRestrict x))
  let G := F.compLinearMap (fun _ => c)
  have e : (F : (Fin k → E) → ℂ) = fun f => G (fun j => a (f j)) :=
    funext fun f => same f _ fun j => (right _).symm
  rw [e]
  exact (mc G).comp (continuous_pi fun j => ha.comp (continuous_apply j))

/-- Version of ChargeWitness.scale with the cutoff depending on the
test. Following LatticeDag.Witness.Tests by Claude, Hope7Happiness. -/
theorem scale_eventually (D : Fin k → Submodule ℂ E)
    (Λ : ℕ → MultilinearMap ℂ (fun _ : Fin k => E) ℂ) (p : Seminorm ℂ E)
    {δ M : ℝ} (δ0 : 0 < δ)
    (h : ∀ g : Fin k → E, (∀ j, g j ∈ D j ∧ p (g j) < δ) → ∀ᶠ N in atTop, ‖Λ N g‖ ≤ M)
    (f : Fin k → E) (hf : ∀ j, f j ∈ D j) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N in atTop, ‖Λ N f‖ ≤ (δ⁻¹) ^ k * M * ∏ j, p (f j) + η := by
  have t : Tendsto (fun ε : ℝ => (δ⁻¹) ^ k * M * ∏ j, (p (f j) + ε)) (𝓝[>] 0)
      (𝓝 ((δ⁻¹) ^ k * M * ∏ j, p (f j))) := by
    have c : Continuous fun ε : ℝ => (δ⁻¹) ^ k * M * ∏ j, (p (f j) + ε) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hsmall⟩ :=
    (Eventually.and (eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi 0)
      (t.eventually_lt_const (lt_add_of_pos_right _ hη))).exists
  set a : Fin k → ℝ := fun j => (p (f j) + ε) * δ⁻¹
  have a0 : ∀ j, 0 < a j := fun j => mul_pos
    (add_pos_of_nonneg_of_pos (apply_nonneg p _) hε) (inv_pos.2 δ0)
  have e : f = fun j => ((a j : ℝ) : ℂ) • (((a j)⁻¹ : ℝ) : ℂ) • f j := by
    funext j
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (a0 j).ne', Complex.ofReal_one, one_smul]
  have b := h (fun j => (((a j)⁻¹ : ℝ) : ℂ) • f j) fun j => ⟨(D j).smul_mem _ (hf j), by
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (a0 j).le), inv_mul_lt_iff₀ (a0 j)]
    have eq : a j * δ = p (f j) + ε := by simp only [a]; field_simp
    rw [eq]
    exact lt_add_of_pos_right _ hε⟩
  have pr : ∏ j, a j = (δ⁻¹) ^ k * ∏ j, (p (f j) + ε) := by
    simp only [a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  filter_upwards [b] with N hN
  refine le_trans ?_ hsmall.le
  conv_lhs => rw [e]
  rw [MultilinearMap.map_smul_univ (Λ N) (fun j => ((a j : ℝ) : ℂ))
    (fun j => (((a j)⁻¹ : ℝ) : ℂ) • f j), norm_smul, norm_prod]
  simp only [Complex.norm_real, Real.norm_of_nonneg (a0 _).le]
  apply (mul_le_mul_of_nonneg_left hN (Finset.prod_nonneg fun j _ => (a0 j).le)).trans
  rw [pr]
  exact le_of_eq (by ring)

#print axioms SectorGap.PeriodBaire.factor
#print axioms SectorGap.PeriodBaire.scale_eventually
end SectorGap.PeriodBaire
