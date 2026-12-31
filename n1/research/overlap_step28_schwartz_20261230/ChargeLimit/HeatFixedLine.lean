import ChargeLimit.HeatCyclic
import ChargeLimit.Glue

/-! A bra in the generated space that is stationary on a word
annihilates its heat difference. Boundary continuity is uniform in
the real displacement in the needed scalar estimate. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

def timeLine (z : ℂ) : Four := fun μ => if μ = 3 then z else 0

lemma timeLine_front (z : ℂ) : timeLine z = front z.im (atTime z.re) := by
  funext μ
  by_cases h : μ = 3
  · subst μ
    simp [timeLine,front,tick,coord,add_comm]
  simp [timeLine,front,tick,coord,atTime,h]

lemma timeLine_future {z : ℂ} (hz : z ∈ Glue.upper) : timeLine z ∈ future := by
  rw [timeLine_front]
  exact front_mem hz _

lemma timeLine_holomorphic : Differentiable ℂ timeLine := by
  apply differentiable_pi.mpr
  intro μ
  by_cases h : μ = 3
  · simp [timeLine,h]
  simp [timeLine,h]

lemma approach_im {z : ℂ} (hz : z.im = 0) :
    Tendsto Complex.im (𝓝[Glue.upper] z) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,self_mem_nhdsWithin⟩
  simpa only [hz] using (Complex.continuous_im.tendsto z).mono_left
    (nhdsWithin_le_nhds (s:=Glue.upper))

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K) {x : E} {w : Word}
include ha

lemma tick_star {s : ℝ} (hs : 0 < s) : star (K.act (tick s)) = K.act (tick s) := by
  simpa using ha.move s hs 0

lemma line_estimate (hw : ∀ a, ⟪x,A.vector V (shiftWord a w)⟫_ℂ = ⟪x,A.vector V w⟫_ℂ)
    {z : ℂ} (hz : z ∈ Glue.upper) :
    ‖⟪x,K.act (timeLine z) (A.vector V w)⟫_ℂ - ⟪x,A.vector V w⟫_ℂ‖ ≤
      ‖K.act (tick z.im) x - x‖ * ‖A.vector V w‖ := by
  have hs : 0 < z.im := hz
  rw [timeLine_front,← Flow.move,ha.translation V w hs,← hw (atTime z.re),
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ha.tick_star hs,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (ha.shift_estimate V w _) (norm_nonneg _))

theorem heat_pair (hx : x ∈ A.cyclic V)
    (hw : ∀ a, ⟪x,A.vector V (shiftWord a w)⟫_ℂ = ⟪x,A.vector V w⟫_ℂ) :
    ⟪x,K.act (tick 1) (A.vector V w)⟫_ℂ = ⟪x,A.vector V w⟫_ℂ := by
  let g (z : ℂ) := ⟪x,K.act (timeLine z) (A.vector V w)⟫_ℂ - ⟪x,A.vector V w⟫_ℂ
  have hd : DifferentiableOn ℂ g Glue.upper :=
    (((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ E (A.vector V w))).differentiable.comp_differentiableOn
      (K.holomorphic.comp timeLine_holomorphic.differentiableOn
        (fun _ hz => timeLine_future hz))).sub_const _
  have ht (z : ℂ) (hz : z.im = 0) : Tendsto g (𝓝[Glue.upper] z) (𝓝 0) := by
    have hu := (K.recover (ha.cyclic_recovered V hx)).comp (approach_im hz)
    have hv := (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const ‖A.vector V w‖
    rw [zero_mul] at hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((show ∀ᶠ y in 𝓝[Glue.upper] z, y ∈ Glue.upper from self_mem_nhdsWithin).mono
        fun _ hy => ha.line_estimate V hw hy) hv
  have he := Glue.boundary_zero hd ht (z:=Complex.I) (show 0 < Complex.I.im from one_pos)
  have hh : timeLine Complex.I = tick 1 := by
    simp [timeLine_front,show atTime 0 = 0 by simp [atTime]]
  unfold g at he
  rw [hh] at he
  exact sub_eq_zero.mp he

end Reflected
end ChargeLimit.Heat
