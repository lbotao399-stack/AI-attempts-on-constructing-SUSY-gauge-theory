import LiUniform

/-!
# Pointwise interval bounds and the self-adjoint lift of a real density
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

theorem positive : PositiveClaim := by
  intro T s X t c y m b S g μ d r l f a z e h
  let o : X → ℂ := fun x => (f x : ℂ)
  have q : MemLp o ∞ μ := by
    refine memLp_top_of_bound
      (Complex.measurable_ofReal.comp_aemeasurable e).aestronglyMeasurable (max (-a) z) ?_
    filter_upwards [h] with x i
    unfold o
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-a) z)).trans
      (by rw [neg_neg]; exact i.1),i.2.trans (le_max_right _ _)⟩
  obtain ⟨B,k,_⟩ := l o q
  let F : C(X,ℝ) := ⟨fun x => (g B x).re,Complex.continuous_re.comp (g B).continuous⟩
  have fe : (F : X → ℝ) =ᵐ[μ] f := by
    filter_upwards [k] with x j
    exact congrArg Complex.re j
  have p := full_support g s d r
  have u : ∀ x, g B x = (F x : ℂ) := by
    apply everywhere p (isClosed_eq (g B).continuous
      (Complex.continuous_ofReal.comp F.continuous))
    filter_upwards [k,fe] with x i v
    change g B x = (F x : ℂ)
    rw [v]
    exact i
  have j : star B = B := by
    apply g.injective
    change g (star B) = g B
    rw [map_star]
    apply ContinuousMap.ext
    intro x
    change conj (g B x) = g B x
    rw [u,Complex.conj_ofReal]
  refine ⟨F,⟨fe,?_,B,u,congrArg Subtype.val j⟩,
    fun _ i => eq_of_ae p (i.1.trans fe.symm)⟩
  apply everywhere p (isClosed_Icc.preimage F.continuous)
  filter_upwards [h,fe] with x i v
  change a ≤ F x ∧ F x ≤ z
  rwa [v]

#print axioms SectorLInfinity.positive
end SectorLInfinity
