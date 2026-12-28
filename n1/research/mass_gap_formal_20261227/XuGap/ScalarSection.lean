import XuGap.CyclicMultiplier

/-!
# Pointwise linear representatives of scalar L² classes

Choose measurable versions only on an algebraic basis. Each input
uses a finite linear combination, with its own exceptional set.
This construction does not assert that evaluation is continuous.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) (y : H) [CompleteSpace H]

structure ScalarSection (μ : Measure Momentum) where
  lift : Lp ℂ 2 μ →ₗ[ℂ] Momentum → ℂ
  meas : ∀ u, Measurable (lift u)
  version : ∀ u, lift u =ᵐ[μ] (u : Momentum → ℂ)

theorem scalar_section (μ : Measure Momentum) : Nonempty (ScalarSection μ) := by
  let b := Module.Free.chooseBasis ℂ (Lp ℂ 2 μ)
  let f := fun i => (Lp.aestronglyMeasurable (b i)).mk _
  let L : Lp ℂ 2 μ →ₗ[ℂ] Momentum → ℂ := b.constr ℂ f
  have h (u : Lp ℂ 2 μ) : Measurable (L u) ∧ L u =ᵐ[μ] (u : Momentum → ℂ) := by
    have hu : u ∈ Submodule.span ℂ (range b) := by rw [b.span_eq]; trivial
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [show L (b i) = f i from b.constr_basis ℂ f i]
      exact ⟨(Lp.aestronglyMeasurable (b i)).stronglyMeasurable_mk.measurable,
        (Lp.aestronglyMeasurable (b i)).ae_eq_mk.symm⟩
    | zero =>
      rw [map_zero]
      exact ⟨measurable_const,(Lp.coeFn_zero _ _ _).symm⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      exact ⟨hx.1.add hy.1,(hx.2.add hy.2).trans (Lp.coeFn_add _ _).symm⟩
    | smul c x _ hx =>
      rw [map_smul]
      refine ⟨(measurable_const (a := c)).smul hx.1,?_⟩
      filter_upwards [hx.2,Lp.coeFn_smul c x] with k hk hc
      simp only [hc,Pi.smul_apply,hk]
  exact ⟨L,fun u => (h u).1,fun u => (h u).2⟩

theorem JointSpectrum.part_read (x : H) {f} (h : BoundedSymbol f) :
    J.cyclicPart y (J.read f x) = J.read f (J.cyclicPart y x) := by
  have g := J.part_zero y (J.perp_invariant y (J.part_perp y x) h)
  rwa [map_sub,map_sub,J.part_self y (J.cyclic_invariant y (J.part_mem y x) h),
    sub_eq_zero] at g

def JointSpectrum.scalarLift (s : ScalarSection (J.vectorMeasure y)) :=
  s.lift.comp (J.scalarPart y).toLinearMap

theorem JointSpectrum.scalar_lift_mul (s : ScalarSection (J.vectorMeasure y))
    (x : H) {f} (h : BoundedSymbol f) :
    ∀ᵐ k ∂J.vectorMeasure y, J.scalarLift y s (J.read f x) k =
      f (splitPosition k) * J.scalarLift y s x k := by
  filter_upwards [s.version (J.scalarPart y x),s.version (J.scalarPart y (J.read f x)),
    J.scalar_multiply y x h] with k a b c
  exact b.trans (c.trans (congrArg (f (splitPosition k) * ·) a.symm))

#print axioms XuGap.scalar_section
#print axioms XuGap.JointSpectrum.part_read
#print axioms XuGap.JointSpectrum.scalar_lift_mul

end XuGap
