import CommonRing.NeutralShell

/-! Close the common coefficient against the varied separated words. Take the same charge inverse before any sector is chosen. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}

structure SeparatedVariation (S : NeutralShell E Y) (ξ : ℂ) where
  square : (S.q.comp S.N.subtype).comp S.b = 0
  D : ℝ → E
  V : Type
  [vg : AddCommGroup V]
  [vm : Module ℂ V]
  s : V
  q : Module.End ℂ V
  chiral : q s = 0
  W : Type
  word : S.I → W
  vary : S.I → W
  empty : W → ℂ
  field : W → E →ₗ[ℂ] ℂ
  product : S.G → ℝ → W → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  ward : ∀ g t i,
    product g t (vary i) s s + product g t (word i) (q s) s +
      product g t (word i) s (q s) = 0
  vacuum : ∀ i, empty (vary i) = 0
  transfer : ∀ i x, S.test i (S.q x) + field (vary i) x = 0
  expansion : ∀ g i, Tendsto (fun t => product g t (vary i) s s -
    ξ * empty (vary i) - field (vary i) (S.act g (D t))) atTop (𝓝 0)

variable (P : SeparatedVariation S ξ)

omit [FiniteDimensional ℂ E] in
theorem SeparatedVariation.closed (g : S.G) (i : S.I) :
    Tendsto (fun t => S.test i (S.q (S.act g (P.D t)))) atTop (𝓝 0) := by
  letI := P.vg
  letI := P.vm
  refine (P.expansion g i).congr (fun t => ?_)
  have hz := P.ward g t i
  simp only [P.chiral,map_zero,LinearMap.zero_apply,add_zero] at hz
  rw [hz,P.vacuum,mul_zero,sub_zero,zero_sub]
  exact (eq_neg_of_add_eq_zero_left (P.transfer i _)).symm

theorem SeparatedVariation.common (c : FinitePart) :
    ∃ y : Y, ∀ l : E →ₗ[ℂ] ℂ,
      c.value (fun t => l (S.project (P.D t))) = l (S.variation y) :=
  rotated_primitive S.μ S.act S.hint S.N S.neutral S.b S.q (S.exactness P.square)
    S.test S.detect P.D P.closed c

theorem SeparatedVariation.periodic
    (m : E →ₗ[ℂ] ℂ) (ward : ∀ y, m (S.variation y) = 0)
    {ξP : ℂ} (U : S.G → ℝ → E)
    (moved : ∀ g, Tendsto (fun t => m (U g t) - m (S.act g (P.D t))) atTop (𝓝 0))
    (periodic : ∀ g, Tendsto (fun t => ξP - ξ - m (U g t)) atTop (𝓝 0)) :
    ξP = ξ :=
  rotated_periodic_value S.μ S.act S.hint S.N S.neutral S.b S.q (S.exactness P.square)
    S.test S.detect P.D P.closed m ward U moved periodic

#print axioms XuGap.NativeSchwartz.SeparatedVariation
#print axioms XuGap.NativeSchwartz.SeparatedVariation.closed
#print axioms XuGap.NativeSchwartz.SeparatedVariation.common
#print axioms XuGap.NativeSchwartz.SeparatedVariation.periodic
end XuGap.NativeSchwartz
