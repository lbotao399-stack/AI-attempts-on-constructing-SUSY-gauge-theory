import XuGap.EffectGraph

/-!
# The vacuum and output bounds from the two corners of one projection
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}

/-- G represents the adjoint on the common smooth core. -/
def AdjointOnCore (F G : Module.End ℂ D) : Prop :=
  ∀ x y : D, ⟪(G y : H),(x : H)⟫_ℂ = ⟪(y : H),(F x : H)⟫_ℂ

theorem AdjointOnCore.closed (h : AdjointOnCore F G) (y : D) {w : H × H}
    (hw : w ∈ fieldGraph F) : ⟪(G y : H),w.1⟫_ℂ = ⟪(y : H),w.2⟫_ℂ := by
  let S := {z : H × H | ⟪(G y : H),z.1⟫_ℂ = ⟪(y : H),z.2⟫_ℂ}
  have hc : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hs : (LinearMap.range (D.subtype.prod (D.subtype.comp F)) : Set (H × H)) ⊆ S := by
    rintro _ ⟨x,rfl⟩
    exact h x y
  exact closure_minimal hs hc hw

variable [CompleteSpace H]

theorem AdjointOnCore.project (h : AdjointOnCore F G) (t : ℝ) (y : D) :
    graphRead F t (inFirst (G y : H)) =
      (t:ℂ) • graphRead F t (inSecond (y : H)) := by
  rw [← map_smul,← sub_eq_zero,← map_sub]
  have k : (scaledGraph F t).orthogonalProjection
      (inFirst (G y : H) - (t:ℂ) • inSecond (y : H)) = 0 := by
    rw [Submodule.orthogonalProjection_eq_zero_iff,Submodule.mem_orthogonal']
    intro w hw
    have e := h.closed y (w := (outFirst w,(t:ℂ) • outSecond w)) hw
    rw [inner_sub_left,inner_smul_left,inner_first,inner_second,Complex.conj_ofReal,sub_eq_zero]
    simpa only [inner_smul_right] using e
  exact congrArg Subtype.val k

def graphEffect (F : Module.End ℂ D) (t : ℝ) : H →L[ℂ] H :=
  outSecond.comp ((graphRead F t).comp inSecond)

def graphRegular (F : Module.End ℂ D) (t : ℝ) : H →L[ℂ] H :=
  (t:ℂ) • outSecond.comp ((graphRead F t).comp inFirst)

theorem graphEffect_norm (F : Module.End ℂ D) (t : ℝ) : ‖graphEffect F t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  exact (WithLp.norm_snd_le H (graphRead F t (inSecond y))).trans
    ((graphRead_bound F t _).trans_eq (pair_second_norm y))

theorem graphEffect_inner (F : Module.End ℂ D) (t : ℝ) (x y : H) :
    ⟪x,graphEffect F t y⟫_ℂ =
      ⟪graphRead F t (inSecond x),graphRead F t (inSecond y)⟫_ℂ := by
  have h : graphRead F t (inSecond y) ∈ scaledGraph F t :=
    ((scaledGraph F t).orthogonalProjection (inSecond y)).property
  change ⟪x,outSecond (graphRead F t (inSecond y))⟫_ℂ = _
  rw [graphRead_symmetric,graphRead_fixed h,inner_second]

theorem graphEffect_value (F : Module.End ℂ D) (t : ℝ) (x : H) :
    ‖⟪x,graphEffect F t x⟫_ℂ‖ = ‖graphRead F t (inSecond x)‖^2 := by
  rw [graphEffect_inner,inner_self_eq_norm_sq_to_K]
  simp

theorem graph_identity (F : Module.End ℂ D) (t : ℝ) (x : D) :
    graphRegular F t x + graphEffect F t (F x) = F x := by
  have k := congrArg outSecond (graphRead_fixed (scaledGraph_mem F t x))
  rw [map_add,map_smul,map_add,map_add,map_smul,map_smul] at k
  change graphRegular F t x + graphEffect F t (F x) = (t:ℂ) • (0:H) + (F x : H) at k
  simpa using k

theorem graph_remainder (F : Module.End ℂ D) {t : ℝ} (ht : 0 ≤ t) (x : D) :
    ‖(F x : H) - graphEffect F t (F x)‖ ≤ t * ‖x‖ := by
  rw [← eq_sub_iff_add_eq.mpr (graph_identity F t x)]
  change ‖(t:ℂ) • outSecond (graphRead F t (inFirst (x:H)))‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le H _).trans
    ((graphRead_bound _ _ _).trans_eq (pair_first_norm _))) ht

theorem AdjointOnCore.vacuum (h : AdjointOnCore F G) (ht : 0 < t) (o : D) :
    ‖graphRead F t (inSecond (o : H))‖ ≤ ‖G o‖ / t := by
  have k := (graphRead_bound F t _).trans_eq (pair_first_norm (G o : H))
  rw [h.project t o,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le] at k
  rwa [le_div_iff₀ ht,mul_comm]

#print axioms XuGap.AdjointOnCore.closed
#print axioms XuGap.AdjointOnCore.project
#print axioms XuGap.graphEffect_norm
#print axioms XuGap.graphEffect_inner
#print axioms XuGap.graphEffect_value
#print axioms XuGap.graph_identity
#print axioms XuGap.graph_remainder
#print axioms XuGap.AdjointOnCore.vacuum

end XuGap
