import BoundedMultiplier
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

open scoped InnerProductSpace NNReal
namespace DotD12Gram

variable {W K H : Type*} [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A word restricted to the invariant vacuum subspace is a bounded
map D into the original space. Its actual compressed Gram is D†D. -/
noncomputable def gram (D : K →L[ℂ] H) : K →L[ℂ] K :=
  D.adjoint.comp D

theorem gram_positive (D : K →L[ℂ] H) : 0 ≤ gram D :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).2
    (ContinuousLinearMap.isPositive_adjoint_comp_self D)

noncomputable def root (D : K →L[ℂ] H) : K →L[ℂ] K := CFC.sqrt (gram D)

theorem root_positive (D : K →L[ℂ] H) : 0 ≤ root D := CFC.sqrt_nonneg _

theorem root_square (D : K →L[ℂ] H) : root D * root D = gram D :=
  CFC.sqrt_mul_sqrt_self _ (gram_positive D)

theorem root_commute (D : K →L[ℂ] H) (z : K →L[ℂ] K)
    (hz : Commute (gram D) z) : Commute (root D) z := by
  exact hz.cfcₙ_nnreal NNReal.sqrt

/-- The positive square root is the actual compressed word Gram, not
a freely supplied norm read. -/
theorem root_gram_read (D : K →L[ℂ] H) (v : K) :
    ⟪D v,D v⟫_ℂ = ⟪root D v,root D v⟫_ℂ := by
  have hself : IsSelfAdjoint (root D) :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).1 (root_positive D)).isSelfAdjoint
  rw [← D.adjoint_inner_right, ← (root D).adjoint_inner_right, hself.adjoint_eq]
  congr 1
  change gram D v = (root D * root D) v
  rw [root_square]

/-- Sectors (10) and (2), now with the square root and Gram reads
constructed directly from the bounded restrictions of the original words.
The compressed commutant and original-word reading remain explicit. -/
theorem extension_from_compressed_grams (eval shifted : W →ₗ[ℂ] H)
    (ω : K) (z : K →L[ℂ] K) (D : W → K →L[ℂ] H)
    (hd : DenseRange eval)
    (hbase : ∀ a, eval a = D a ω)
    (hshift : ∀ a, shifted a = D a (z ω))
    (hc : ∀ a, Commute (gram (D a)) z) :
    ∃! Z : H →L[ℂ] H, (∀ a, Z (eval a) = shifted a) ∧ ‖Z‖ ≤ ‖z‖ := by
  apply DotD12Multiplier.original_bounded_multiplier eval shifted ω z
    (fun a => root (D a)) hd
  · intro a
    rw [hbase]
    exact root_gram_read (D a) ω
  · intro a
    rw [hshift]
    exact root_gram_read (D a) (z ω)
  · intro a
    have h := congrArg (fun f : K →L[ℂ] K => f ω) (root_commute (D a) z (hc a)).eq
    exact h

end DotD12Gram
#print axioms DotD12Gram.gram_positive
#print axioms DotD12Gram.root_positive
#print axioms DotD12Gram.root_square
#print axioms DotD12Gram.root_commute
#print axioms DotD12Gram.root_gram_read
#print axioms DotD12Gram.extension_from_compressed_grams
