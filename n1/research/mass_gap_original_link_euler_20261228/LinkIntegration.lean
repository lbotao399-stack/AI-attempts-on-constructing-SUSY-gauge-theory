import XuGap.WeightVelocity

/-!
# Haar integration by parts in original variables

The two pieces in each equation are separately integrable. Only the
product with the collar must be differentiated outside the sign ball.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n] {l : Link n} {a : Fin 3}

theorem LinkC1.mul {f g : Config n → ℂ} (hf : LinkC1 l a f) (hg : LinkC1 l a g) :
    LinkC1 l a (fun V => f V * g V) :=
  fun p hp => (hf p hp).mul (hg p hp)

theorem linkC1_const (l : Link n) (a : Fin 3) (v : ℂ) : LinkC1 l a (fun _ => v) :=
  fun _ _ => pathC1_const _

omit [NeZero n] in
theorem linkAction_const (l : Link n) (a : Fin 3) (v : ℂ) (U : Config n) :
    linkAction l a (fun _ => v) U = 0 := pathSpeed_const v

theorem linkAction_mul {f g : Config n → ℂ} (hf : LinkC1 l a f) (hg : LinkC1 l a g)
    {U : Config n} (h : signBall U) :
    linkAction l a (fun V => f V * g V) U =
      linkAction l a f U * g U + f U * linkAction l a g U := by
  have he : signBall (oneLinkPath l a (0,U)) := by rwa [oneLink_zero]
  simpa only [oneLink_zero] using pathSpeed_mul (hf _ he) (hg _ he)

theorem linkAction_weighted (β : ℝ) {f : Config n → ℂ} (hf : LinkC1 l a f) (U : Config n) :
    linkAction l a (fun V => linkWeight β V * f V) U =
      linkAction l a (linkWeight β) U * f U + linkWeight β U * linkAction l a f U := by
  have hd := (oneLink_regular l a).weighted_speed β (hf (0,U))
  change _ = pathSpeed (pathWeight β (oneLinkPath l a)) (0,U) * f (oneLinkPath l a (0,U)) +
    linkWeight β (oneLinkPath l a (0,U)) * pathSpeed (fun z => f (oneLinkPath l a z)) (0,U) at hd
  rw [oneLink_zero] at hd
  exact hd

theorem linkWeight_nonzero_signBall (β : ℝ) {U : Config n} (h : linkWeight β U ≠ 0) :
    signBall U := active_signBall β U (fun h0 => h (by simp [linkWeight,h0]))

omit [NeZero n] in
theorem link_cont_integrable {f : Config n → ℂ} (hf : Continuous f) :
    Integrable f (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem link_ibp (β : ℝ) {f : Config n → ℂ} (hf : LinkC1 l a f) :
    Integrable (fun V => linkAction l a (linkWeight β) V * f V) (linkMeasure n) ∧
    Integrable (fun V => linkWeight β V * linkAction l a f V) (linkMeasure n) ∧
      (∫ V, linkAction l a (linkWeight β) V * f V ∂linkMeasure n) +
      (∫ V, linkWeight β V * linkAction l a f V ∂linkMeasure n) = 0 := by
  have h₁ := link_cont_integrable
    (linkWeight_continuous_mul l a β (fun _ h => linkValue_continuous hf h)).2
  have h₂ := link_cont_integrable
    (linkWeight_continuous_mul l a β (fun _ h => linkAction_continuous hf h)).1
  refine ⟨h₁,h₂,?_⟩
  rw [← integral_add h₁ h₂]
  simp_rw [← linkAction_weighted β hf]
  exact (linkAction_haar_zero l a (fun V => linkWeight β V * f V)
    (fun p => (oneLink_regular l a).weighted β (hf p))).2

end XuGap

#print axioms XuGap.LinkC1.mul
#print axioms XuGap.linkC1_const
#print axioms XuGap.linkAction_const
#print axioms XuGap.linkAction_mul
#print axioms XuGap.linkAction_weighted
#print axioms XuGap.linkWeight_nonzero_signBall
#print axioms XuGap.link_cont_integrable
#print axioms XuGap.link_ibp
