import XuGap.WardHandoff

/-!
# Passing the coefficient to one sector

The sector may use different collision representatives. Only the
scalar and the maps on the common quotient must agree. No uniform
bound on the sector mean across sectors is assumed.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {α β : Type} {l : Filter α} {p : Filter β}
    {i : V →ₗ[ℂ] E} {q : V →ₗ[ℂ] W} {d : Y →ₗ[ℂ] E}
    {a : W →L[ℂ] D} {b : α → W →L[ℂ] D}
    {x : α → V} {m : α → β → E →ₗ[ℂ] ℂ} {P : β → ℂ} {ξ : ℂ} {C : ℝ}

def ReadsSector (l : Filter α) (i : V →ₗ[ℂ] E) (d : Y →ₗ[ℂ] E)
    (x : α → V) (ξ v : ℂ) : Prop :=
  ∃ M : E →L[ℂ] ℂ, (∀ y, M (d y) = 0) ∧
     Tendsto (fun r => v^2 - ξ - M (i (x r))) l (𝓝 0)

variable {v : ℂ}

theorem ReadsSector.constant (h : ReadsSector l i d x ξ v) :
    ∃ M : E →L[ℂ] ℂ, AuxiliaryRead l (⊤ : Filter Unit) i d x
      (fun _ _ => M.toLinearMap) (fun _ => v^2) ξ ‖M‖ := by
  obtain ⟨M,k,f⟩ := h
  refine ⟨M,M.opNorm_nonneg,Eventually.of_forall (fun _ y => ?_),
    Eventually.of_forall (fun _ y => ?_),fun δ hδ => ?_⟩
  · exact Eventually.of_forall fun _ => M.le_opNorm y
  · change Tendsto (fun _ : Unit => M (d y)) ⊤ (𝓝 0)
    rw [k y]
    exact tendsto_const_nhds
  · filter_upwards [Metric.tendsto_nhds.mp f δ hδ] with r hr
    rw [dist_eq_norm,sub_zero] at hr
    exact Eventually.of_forall fun _ => hr

theorem ReadsSector.squared [l.NeBot] [FiniteDimensional ℂ W] [FiniteDimensional ℂ D]
    (f : ReadsSector l i d x ξ v) (g : WardExact i q d)
    (ha : Function.Injective a) (hb : Tendsto b l (𝓝 a))
    (t : Tendsto (fun r => b r (q (x r))) l (𝓝 0)) :
    v^2 = ξ := by
  obtain ⟨_,m⟩ := f.constant
  exact tendsto_nhds_unique tendsto_const_nhds (m.transfer g ha hb t)

#print axioms XuGap.ReadsSector.constant
#print axioms XuGap.ReadsSector.squared
end XuGap
