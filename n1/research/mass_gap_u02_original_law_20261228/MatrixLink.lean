import XuGap.ActualSU2HaarU01
import XuGap.FundamentalDoublet

/-!
# Identify the canonical matrix subgroup and its probability Haar

All equalities use the nested subtype in the original U01 regulator.
-/

noncomputable section
open Matrix MeasureTheory
open scoped Quaternion Matrix.L2OpNorm
namespace XuGap

open ActualSU2HaarU01

def matrixLink : GaugeSU →ₙ* SU2 where
  toFun u := ⟨⟨spinDoublet u, (mem_specialUnitaryGroup_iff.mp (spinDoublet_mem u)).1⟩,
    (mem_specialUnitaryGroup_iff.mp (spinDoublet_mem u)).2⟩
  map_mul' u v := mat_injective (spinDoublet_mul u v)

theorem matrixLink_mat (u : GaugeSU) : mat (matrixLink u) = spinDoublet u := rfl

theorem matrixLink_inv (u : GaugeSU) : matrixLink u⁻¹ = (matrixLink u)⁻¹ :=
  mat_injective (spinDoublet_star u)

theorem matrixLink_continuous : Continuous matrixLink :=
  ((spinDoublet_isometry.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _

theorem matrixLink_bijective : Function.Bijective matrixLink := by
  constructor
  · intro u v h
    exact Subtype.ext (spinDoublet_injective (congrArg mat h))
  · intro u
    obtain ⟨v,hv⟩ := spinDoublet_onto _ (mat_mem_special u)
    exact ⟨v,mat_injective hv⟩

theorem matrixLink_haar : MeasurePreserving matrixLink linkHaar haar := by
  have hf := matrixLink_continuous.measurable
  haveI : IsProbabilityMeasure (linkHaar.map matrixLink) :=
    isProbabilityMeasure_map hf.aemeasurable
  haveI : (linkHaar.map matrixLink).IsMulLeftInvariant :=
    isMulLeftInvariant_map (μ := linkHaar) matrixLink hf matrixLink_bijective.2
  exact ⟨hf,haar_unique _⟩

theorem matrixLink_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SU2 → E) :
    (∫ u, f (matrixLink u) ∂linkHaar) = ∫ u, f u ∂haar :=
  matrixLink_haar.integral_comp
    (matrixLink_continuous.isClosedEmbedding matrixLink_bijective.1).measurableEmbedding _

end XuGap

#print axioms XuGap.matrixLink_mat
#print axioms XuGap.matrixLink_inv
#print axioms XuGap.matrixLink_continuous
#print axioms XuGap.matrixLink_bijective
#print axioms XuGap.matrixLink_haar
#print axioms XuGap.matrixLink_integral
