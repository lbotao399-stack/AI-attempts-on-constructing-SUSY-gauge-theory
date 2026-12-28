import XuGap.CyclicScalar

/-!
# The cyclic coefficients intertwine the full bounded Borel calculus
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) (y : H) [CompleteSpace H]

theorem BoundedSymbol.conjugate {f} (h : BoundedSymbol f) :
    BoundedSymbol (fun p => star (f p)) := by
  obtain ⟨C,hC⟩ := h.2
  exact ⟨continuous_star.measurable.comp h.1,C,fun p => by simpa using hC p⟩

theorem JointSpectrum.perp_invariant {x : H}
    (hx : x ∈ (J.cyclic y)ᗮ) {f} (h : BoundedSymbol f) :
    J.read f x ∈ (J.cyclic y)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  rw [J.starLaw h]
  exact Submodule.inner_left_of_mem_orthogonal (J.cyclic_invariant y hu h.conjugate) hx

theorem JointSpectrum.scalar_zero {x : H} (hx : x ∈ (J.cyclic y)ᗮ) :
    J.scalarPart y x = 0 := by
  rw [← norm_eq_zero,← J.scalar_norm,J.part_zero y hx,norm_zero]

theorem scalar_relation_closed {μ : Measure Momentum} {a b : ℕ → Lp ℂ 2 μ}
    {u v : Lp ℂ 2 μ} {f : Momentum → ℂ}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (h : ∀ n, ∀ᵐ k ∂μ, b n k = f k * a n k) :
    ∀ᵐ k ∂μ, v k = f k * u k := by
  obtain ⟨i,hi,g⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨j,hj,q⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hb.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [g,q,ae_all_iff.mpr h] with k hg hq he
  exact tendsto_nhds_unique hq (((hg.comp hj.tendsto_atTop).const_mul (f k)).congr
    (fun n => (he (i (j n))).symm))

theorem JointSpectrum.scalar_cyclic {x : H} (hx : x ∈ J.cyclic y)
    {f} (h : BoundedSymbol f) :
    ∀ᵐ k ∂J.vectorMeasure y, J.scalarPart y (J.read f x) k =
      f (splitPosition k) * J.scalarPart y x k := by
  obtain ⟨g,hg,ht⟩ := J.cyclic_approx y hx
  refine scalar_relation_closed (f := f ∘ splitPosition)
    (((J.scalarPart y).continuous.tendsto _).comp ht)
    ((((J.scalarPart y).continuous.comp (J.read f).continuous).tendsto _).comp ht) ?_
  intro n
  change ∀ᵐ k ∂J.vectorMeasure y, J.scalarPart y (J.read f (J.read (g n) y)) k =
    f (splitPosition k) * J.scalarPart y (J.read (g n) y) k
  rw [← ContinuousLinearMap.mul_apply,← J.mul h (hg n)]
  filter_upwards [J.scalar_read y (h.product (hg n)),J.scalar_read y (hg n)] with k ha hb
  rw [ha,hb]
  rfl

theorem JointSpectrum.scalar_multiply (x : H) {f} (h : BoundedSymbol f) :
    ∀ᵐ k ∂J.vectorMeasure y, J.scalarPart y (J.read f x) k =
      f (splitPosition k) * J.scalarPart y x k := by
  have a := J.scalar_zero y (J.part_perp y x)
  have b := J.scalar_zero y (J.perp_invariant y (J.part_perp y x) h)
  rw [map_sub,sub_eq_zero] at a
  rw [map_sub,map_sub,sub_eq_zero] at b
  rw [a,b]
  exact J.scalar_cyclic y (J.part_mem y x) h

#print axioms XuGap.BoundedSymbol.conjugate
#print axioms XuGap.JointSpectrum.perp_invariant
#print axioms XuGap.JointSpectrum.scalar_zero
#print axioms XuGap.scalar_relation_closed
#print axioms XuGap.JointSpectrum.scalar_cyclic
#print axioms XuGap.JointSpectrum.scalar_multiply

end XuGap
