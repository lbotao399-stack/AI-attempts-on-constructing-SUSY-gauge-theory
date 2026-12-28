import XuGap.EffectCorners

/-!
# Simultaneous quantitative approximation of the field and its adjoint on the core
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}
variable [CompleteSpace H]

theorem regularizes (h : AdjointOnCore F G) (ht : 0 < t) (x : D) :
    ‖graphRegular F t x - (F x : H)‖ ≤ ‖G (F x)‖ / t := by
  have e := graph_identity F t x
  rw [show graphRegular F t x - (F x : H) = -graphEffect F t (F x) from
    by rw [eq_sub_iff_add_eq.mpr e]; abel,norm_neg]
  exact (WithLp.norm_snd_le H (graphRead F t (inSecond (F x : H)))).trans
    (h.vacuum ht (F x))

theorem graphRegular_star (h : AdjointOnCore F G) (t : ℝ) (y : D) :
    star (graphRegular F t) y = outFirst (graphRead F t (inFirst (G y : H))) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← inner_first,h.project,inner_smul_right,← graphRead_symmetric]
  change ⟪(t:ℂ) • outSecond (graphRead F t (inFirst x)),(y:H)⟫_ℂ = _
  rw [inner_smul_left,Complex.conj_ofReal]
  rw [← inner_conj_symm (outSecond _) _,← inner_conj_symm (graphRead F t _) _,inner_second]

theorem first_error (F : Module.End ℂ D) (ht : 0 < t) (y : D) :
    ‖outFirst (graphRead F t (inFirst (y : H))) - (y:H)‖ ≤ ‖F y‖ / t := by
  have e := congrArg outFirst (graphRead_fixed (scaledGraph_mem F t y))
  rw [map_add,map_smul,map_add,map_add,map_smul,map_smul] at e
  change (t:ℂ) • outFirst (graphRead F t (inFirst (y:H))) +
    outFirst (graphRead F t (inSecond (F y : H))) = (t:ℂ) • (y:H) + 0 at e
  rw [add_zero] at e
  have l : (t:ℂ) • (outFirst (graphRead F t (inFirst (y:H))) - (y:H)) =
      -outFirst (graphRead F t (inSecond (F y : H))) := by
    rw [smul_sub,← e]
    abel
  have b := (WithLp.norm_fst_le H (graphRead F t (inSecond (F y : H)))).trans
    ((graphRead_bound _ _ _).trans_eq (pair_second_norm _))
  have k := congrArg norm l
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le,norm_neg] at k
  rw [le_div_iff₀ ht,mul_comm,k]
  exact b

theorem regularizes_star (h : AdjointOnCore F G) (ht : 0 < t) (y : D) :
    ‖star (graphRegular F t) y - (G y : H)‖ ≤ ‖F (G y)‖ / t := by
  rw [graphRegular_star h]
  exact first_error F ht (G y)

#print axioms XuGap.regularizes
#print axioms XuGap.graphRegular_star
#print axioms XuGap.first_error
#print axioms XuGap.regularizes_star

end XuGap
