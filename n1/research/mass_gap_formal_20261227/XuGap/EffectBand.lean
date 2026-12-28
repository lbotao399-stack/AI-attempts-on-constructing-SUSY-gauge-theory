import XuGap.EffectLocal

/-!
# From the even measurement to a sharp bound on the cut output
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}
variable {R W Γ : H →L[ℂ] H}
variable [CompleteSpace H] {M : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {V : H →L[ℂ] H} {o : D} {r c : ℝ}

theorem graphEffect_hermitian (F : Module.End ℂ D) (t : ℝ) :
    IsSelfAdjoint (graphEffect F t) := by
  show star (graphEffect F t) = graphEffect F t
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (graphEffect F t x) y,graphEffect_inner,graphEffect_inner,inner_conj_symm]

theorem graphEffect_band (F : Module.End ℂ D) (t : ℝ) (hv : IsSelfAdjoint V) (x : H) :
    ‖graphEffect F t (V x)‖^2 ≤ ‖V * graphEffect F t * V‖ * ‖x‖^2 := by
  have h : ⟪V x,graphEffect F t (V x)⟫_ℂ = ⟪x,(V * graphEffect F t * V) x⟫_ℂ := by
    conv_rhs =>
      rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
        show star V = V from hv]
  have a : ‖graphEffect F t (V x)‖ ≤ ‖graphRead F t (inSecond (V x))‖ :=
    WithLp.norm_snd_le H _
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  rw [← graphEffect_value,h]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans_eq ?_)
  ring

theorem graphEffect_output (F : Module.End ℂ D) (t : ℝ) (hv : IsSelfAdjoint V) {u : ℝ}
    (hu : 0 ≤ u) (h : ‖V * graphEffect F t * V‖ ≤ u^2) :
    ‖V * graphEffect F t‖ ≤ u := by
  rw [← norm_star (V * graphEffect F t),star_mul,show star V = V from hv,
    show star (graphEffect F t) = graphEffect F t from graphEffect_hermitian F t]
  apply ContinuousLinearMap.opNorm_le_bound _ hu
  intro x
  rw [ContinuousLinearMap.mul_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (graphEffect_band F t hv x).trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem graphEffect_cut (h : AdjointOnCore F G) (ht : 0 < t) (hv : IsSelfAdjoint V)
    (hn : ‖V‖ ≤ 1) (hi : V*V = V) (hc : 0 ≤ c)
    (hm : ‖V * (graphEffect F t - ⟪(o:H),graphEffect F t o⟫_ℂ • (1 : H →L[ℂ] H)) * V‖ ≤ c) :
    ‖V * graphEffect F t‖ ≤ √c + ‖G o‖/t := by
  let w := ⟪(o:H),graphEffect F t o⟫_ℂ
  have hw : ‖w‖ ≤ (‖G o‖/t)^2 := by
    rw [show ‖w‖ = _ from graphEffect_value F t (o:H)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.vacuum ht o) 2
  have hb : ‖w • V‖ ≤ (‖G o‖/t)^2 :=
    (norm_smul w V).trans_le ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hw)
  rw [mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,hi] at hm
  apply graphEffect_output F t hv (by positivity)
  have k := norm_sub_norm_le (V * graphEffect F t * V) (w • V)
  have u : ‖V * graphEffect F t * V‖ ≤ c + (‖G o‖/t)^2 :=
    (sub_le_iff_le_add.mp (k.trans hm)).trans (add_le_add_left hb _)
  refine u.trans ?_
  nlinarith [Real.sq_sqrt hc,mul_nonneg (Real.sqrt_nonneg c)
    (show 0 ≤ ‖G o‖/t by positivity)]

#print axioms XuGap.graphEffect_hermitian
#print axioms XuGap.graphEffect_band
#print axioms XuGap.graphEffect_output
#print axioms XuGap.graphEffect_cut

end XuGap
