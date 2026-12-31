import ChargeLimit.HeatWordRead
import ChargeLimit.WordPairing
import Mathlib.Analysis.InnerProductSpace.Convex

/-! The kernel of one bounded operator gives the full fixed space. A unit
vector in it defines normalized invariant endpoints, without uniqueness. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

lemma convex_future : Convex ℝ future := by
  intro z hz w hw a b ha hb he
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simpa [show b = 1 by simpa using he] using hw
  rcases hb.eq_or_lt with hb|hb
  · subst b
    simpa [show a = 1 by simpa using he] using hz
  have hs (t : ℝ) (v : Four) : vectorIm (t • v) = t • vectorIm v := by
    ext μ
    simp [vectorIm]
  exact future_add_mem (show a • z ∈ future by
    change strictFuture (vectorIm _)
    rw [hs]
    exact future_scale hz ha) (show b • w ∈ future by
    change strictFuture (vectorIm _)
    rw [hs]
    exact future_scale hw hb)

omit [CompleteSpace E] in
lemma contract_vec {M : EndOp E} (hm : ‖M‖ ≤ 1) (x : E) : ‖M x‖ ≤ ‖x‖ :=
  (M.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_eq (one_mul _))

omit [CompleteSpace E] in
lemma fixed_of_pair {M : EndOp E} (hm : ‖M‖ ≤ 1) {x : E}
    (h : ⟪M x,x⟫_ℂ = ⟪x,x⟫_ℂ) : M x = x := by
  have he : ‖M x - x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜:=ℂ),h,inner_self_eq_norm_sq]
    nlinarith [sq_le_sq₀ (norm_nonneg (M x)) (norm_nonneg x) |>.mpr (contract_vec hm x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

namespace Flow

def fixed (K : Flow E) : Submodule ℂ E := (K.act (tick 1) - 1).ker

variable {x : E}

omit [CompleteSpace E] in
lemma fixed_iff : x ∈ K.fixed ↔ K.act (tick 1) x = x := by
  simp [fixed,sub_eq_zero]

instance (K : Flow E) : CompleteSpace K.fixed :=
  (K.act (tick 1) - 1).isClosed_ker.completeSpace_coe

theorem constant (hx : x ∈ K.fixed) (z : Four) (hz : z ∈ future) : K.act z x = x := by
  have hd : DifferentiableOn ℂ (fun v => K.act v x) future :=
    (ContinuousLinearMap.apply ℂ E x).differentiable.comp_differentiableOn K.holomorphic
  have he := fixed_iff.mp hx
  have hm : IsMaxOn (norm ∘ fun v => K.act v x) future (tick 1) := by
    intro w hw
    change ‖K.act w x‖ ≤ ‖K.act (tick 1) x‖
    rw [he]
    exact contract_vec (K.contract w hw) x
  letI := InnerProductSpace.rclikeToReal ℂ E
  exact (Complex.eqOn_of_isPreconnected_of_isMaxOn_norm convex_future.isPreconnected
    future_open hd (tick_future one_pos) hm hz).trans he

theorem constant_star (hx : x ∈ K.fixed) (z : Four) (hz : z ∈ future) : star (K.act z) x = x := by
  refine fixed_of_pair (by rw [norm_star]; exact K.contract z hz) ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,K.constant hx z hz]

theorem expectation (hx : x ∈ K.fixed) (u : Four) (hu : u ∈ future) (v : Four) (hv : v ∈ future)
    (M : EndOp E) : ⟪x,(K.act u * M * K.act v) x⟫_ℂ = ⟪x,M x⟫_ℂ := by
  change ⟪x,K.act u (M (K.act v x))⟫_ℂ = _
  rw [K.constant hx v hv,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,K.constant_star hx u hu]

end Flow

structure UnitEnd (K : Flow E) where
  vec : E
  fixed : vec ∈ K.fixed
  unit : ‖vec‖ = 1

namespace UnitEnd
variable (V : UnitEnd K)

def ends : Ends K where
  read := (innerSL ℂ V.vec).comp (ContinuousLinearMap.apply ℂ E V.vec)
  one := by
    change ⟪V.vec,V.vec⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K,V.unit]
    simp
  contract := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
    change ‖⟪V.vec,M V.vec⟫_ℂ‖ ≤ 1 * ‖M‖
    refine (norm_inner_le_norm _ _).trans ?_
    rw [V.unit,one_mul,one_mul]
    exact (M.le_opNorm V.vec).trans_eq (by rw [V.unit,mul_one])
  invariant := fun _ hs => K.expectation V.fixed _ (tick_future hs) _ (tick_future hs)

theorem strong : V.ends.Fixed := K.expectation V.fixed

end UnitEnd
end ChargeLimit.Heat
