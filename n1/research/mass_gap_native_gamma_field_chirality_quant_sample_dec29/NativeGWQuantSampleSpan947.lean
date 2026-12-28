import XuGap.NativeSampleQuantitativeGram947
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.Subspace
namespace XuGap.NativeGWQuantSampleSpan947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators InnerProductSpace
open XuGap.NativeSampleQuantitativeGram947
variable {I E F:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem quantitativeGram_independent (v:I→E) (ε:ℝ) (hε:0≤ε) (hε1:ε≤1)
    (hsmall:(Fintype.card I:ℝ)*ε≤1/2)
    (hGram:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ‖≤ε):
    LinearIndependent ℂ v:=by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h:=coeff_l1_bound v 2 ε (by norm_num) hε hsmall
    (gram_column_norm v ε hε1 hGram) hGram c
  rw [hc,norm_zero,mul_zero] at h
  have hp:‖c p‖≤0:=(Finset.single_le_sum (fun q (_ : q∈Finset.univ)=>norm_nonneg (c q)) (Finset.mem_univ p)).trans h
  exact norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))

/-- The actual low comparison sample span lies in the specified
chirality P (or its true orthogonal complement). The Gram and
pointwise residual on the actual roster give full rank and operator
smallness on its ENTIRE span, not only on the sampled columns. -/
theorem quantitativeGram_chiral_span (P:Submodule ℂ E)
    (v:I→P) (A:E→ₗ[ℂ]F) (ε a:ℝ) (hε:0≤ε) (hε1:ε≤1) (ha:0≤a)
    (hsmall:(Fintype.card I:ℝ)*ε≤1/2)
    (hGram:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ‖≤ε)
    (hA:∀ p,‖A (v p:E)‖≤a):
    ∃ L:Submodule ℂ P,Module.finrank ℂ L=Fintype.card I ∧
      ∀ u∈L,‖A (u:E)‖≤(4*(Fintype.card I:ℝ)*a)*‖u‖:=by
  let L:=Submodule.span ℂ (Set.range v)
  refine ⟨L,finrank_span_eq_card (quantitativeGram_independent v ε hε hε1 hsmall hGram),?_⟩
  intro u hu
  obtain ⟨c,hc⟩:∃ c:I→ℂ,∑ p:I,c p • v p=u:=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  have h:=linearCombination_residual (A.comp P.subtype) v 2 ε a (by norm_num)
    hε ha hsmall (gram_column_norm v ε hε1 hGram) hGram hA c
  rw [hc] at h
  change ‖A (u:E)‖≤(2*(Fintype.card I:ℝ)*2*a)*‖u‖ at h
  exact h.trans_eq (by ring)

end
end XuGap.NativeGWQuantSampleSpan947
#print axioms XuGap.NativeGWQuantSampleSpan947.quantitativeGram_independent
#print axioms XuGap.NativeGWQuantSampleSpan947.quantitativeGram_chiral_span
