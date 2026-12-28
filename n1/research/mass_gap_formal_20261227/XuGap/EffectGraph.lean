import XuGap.LiftShort
import XuGap.BallSmall
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Xu D.3. Orthogonal projection onto the rescaled closed graph
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}

abbrev PairedSpace (H : Type*) := WithLp 2 (H × H)

def inFirst : H →L[ℂ] PairedSpace H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ H H)

def inSecond : H →L[ℂ] PairedSpace H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ H H)

def outFirst : PairedSpace H →L[ℂ] H :=
  (ContinuousLinearMap.fst ℂ H H).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

def outSecond : PairedSpace H →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ H H).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

theorem pair_first_norm (x : H) : ‖inFirst x‖ = ‖x‖ := WithLp.norm_equiv_symm_fst 2 H H x

theorem pair_second_norm (x : H) : ‖inSecond x‖ = ‖x‖ := WithLp.norm_equiv_symm_snd 2 H H x

theorem inner_first (x : H) (w : PairedSpace H) :
    ⟪inFirst x,w⟫_ℂ = ⟪x,outFirst w⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  change ⟪x,outFirst w⟫_ℂ + ⟪(0:H),w.snd⟫_ℂ = _
  rw [inner_zero_left,add_zero]

theorem inner_second (x : H) (w : PairedSpace H) :
    ⟪inSecond x,w⟫_ℂ = ⟪x,outSecond w⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:H),w.fst⟫_ℂ + ⟪x,outSecond w⟫_ℂ = _
  rw [inner_zero_left,zero_add]

def scalePair (t : ℝ) : PairedSpace H →L[ℂ] H × H :=
  outFirst.prod ((t:ℂ) • outSecond)

def scaledGraph (F : Module.End ℂ D) (t : ℝ) : Submodule ℂ (PairedSpace H) :=
  (fieldGraph F).comap (scalePair t).toLinearMap

theorem scaledGraph_closed (F : Module.End ℂ D) (t : ℝ) :
    IsClosed (scaledGraph F t : Set (PairedSpace H)) :=
  (fieldGraph_closed F).preimage (scalePair t).continuous

theorem scaledGraph_mem (F : Module.End ℂ D) (t : ℝ) (x : D) :
    (t:ℂ) • inFirst (x : H) + inSecond (F x : H) ∈ scaledGraph F t := by
  change ((t:ℂ) • (x : H) + 0, (t:ℂ) • ((t:ℂ) • (0:H) + (F x : H))) ∈ fieldGraph F
  rw [add_zero,smul_zero,zero_add]
  exact (fieldGraph F).smul_mem (t:ℂ) (fieldGraph_mem F x)

variable [CompleteSpace H]

instance scaledComplete (F : Module.End ℂ D) (t : ℝ) : CompleteSpace (scaledGraph F t) :=
  (scaledGraph_closed F t).completeSpace_coe

def graphRead (F : Module.End ℂ D) (t : ℝ) : PairedSpace H →L[ℂ] PairedSpace H :=
  (scaledGraph F t).subtypeL.comp (scaledGraph F t).orthogonalProjection

theorem graphRead_bound (F : Module.End ℂ D) (t : ℝ) (x : PairedSpace H) :
    ‖graphRead F t x‖ ≤ ‖x‖ :=
  ((scaledGraph F t).orthogonalProjection.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (scaledGraph F t).orthogonalProjection_norm_le)

theorem graphRead_symmetric (F : Module.End ℂ D) (t : ℝ) (x y : PairedSpace H) :
    ⟪graphRead F t x,y⟫_ℂ = ⟪x,graphRead F t y⟫_ℂ :=
  (scaledGraph F t).inner_orthogonalProjection_left_eq_right x y

theorem graphRead_fixed {x : PairedSpace H} (h : x ∈ scaledGraph F t) :
    graphRead F t x = x :=
  Submodule.orthogonalProjection_eq_self_iff.mpr h

#print axioms XuGap.pair_first_norm
#print axioms XuGap.pair_second_norm
#print axioms XuGap.inner_first
#print axioms XuGap.inner_second
#print axioms XuGap.scaledGraph_closed
#print axioms XuGap.scaledGraph_mem
#print axioms XuGap.graphRead_bound
#print axioms XuGap.graphRead_symmetric
#print axioms XuGap.graphRead_fixed

end XuGap
