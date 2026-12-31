import ChargeLimit.MeanProjection

/-! A subensemble of any invariant law defines a bounded functional
of the aggregate GNS vector. Only first moments of words are used. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered
variable {S : Type} [MeasurableSpace S] {P : Measure S}
    {M : S → Word → ℂ} {m : Word → ℂ}

lemma set_le_square [IsProbabilityMeasure P] {f : S → ℂ} {g : S → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : ∀ᵐ s ∂P, ‖f s‖^2 ≤ g s)
    (A : Set S) : ‖∫ s in A, f s ∂P‖^2 ≤ ∫ s, g s ∂P := by
  let b := ∫ s, ‖f s‖ ∂P
  have hb : ‖∫ s in A, f s ∂P‖ ≤ b :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hf.norm (Eventually.of_forall fun s => norm_nonneg _))
  have h : (∫ s, (2*b) * ‖f s‖ ∂P) ≤ ∫ s, b^2 + g s ∂P := by
    refine integral_mono_ae (hf.norm.const_mul _) ((integrable_const _).add hg) ?_
    filter_upwards [hh] with s ht
    nlinarith [sq_nonneg (b - ‖f s‖)]
  rw [integral_const_mul,integral_add (integrable_const _) hg,integral_const,
    probReal_univ,one_smul] at h
  change 2*b*b ≤ b^2 + _ at h
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by linarith)

namespace WordMean
variable (h : WordMean P M m)
include h

lemma read (v : Formal) : MeanValue P (fun s => readSum (M s) v) (readSum m v) := by
  simp_rw [read_gram]
  exact h.form _ _

lemma part_bound [IsProbabilityMeasure P] (hs : ∀ᵐ s ∂P, InvariantState (M s))
    (A : Set S) (v : Formal) : ‖∫ s in A, readSum (M s) v ∂P‖^2 ≤ square m v := by
  have hg := h.form v v
  have he : (∫ s, square (M s) v ∂P) = square m v :=
    (integral_re hg.integrable).trans (congrArg Complex.re hg.mean)
  rw [← he]
  refine set_le_square (h.read _).integrable hg.integrable.re ?_ _
  filter_upwards [hs] with s ht
  simpa only [sub_zero] using! ht.bound v (Submodule.zero_mem differences)

def part (h : WordMean P M m) (A : Set S) : Formal →ₗ[ℂ] ℂ where
  toFun v := ∫ s in A, readSum (M s) v ∂P
  map_add' v w := by
    simp only [map_add]
    exact integral_add (h.read v).integrable.integrableOn (h.read w).integrable.integrableOn
  map_smul' z v := by
    simp only [map_smul,RingHom.id_apply]
    exact integral_smul _ _

end WordMean
end ChargeLimit.GNS
