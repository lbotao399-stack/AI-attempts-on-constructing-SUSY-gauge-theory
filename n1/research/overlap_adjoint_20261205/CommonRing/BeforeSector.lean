import CommonRing.Oriented

/-! Only integrate the finite-dimensional reading after the radial finite part has been applied. -/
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

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    {J : Type} (test : J → (ℂ × E) →ₗ[ℂ] ℂ)
    (detect : ∀ v, (∀ i, test i v = 0) → v = 0)

omit [FiniteDimensional ℂ E] in
theorem charge_coordinates (ξ : ℂ) (l : (ℂ × E) →ₗ[ℂ] ℂ) (w : E) :
    l (ξ,w) = l (ξ,0) + (l.comp (LinearMap.inr ℂ ℂ E)) w := by
  simpa only [Prod.mk_add_mk,add_zero,zero_add,LinearMap.comp_apply,LinearMap.inr_apply] using
    map_add l (ξ,0) (0,w)

include detect in
theorem mean_before_sectors (P : SeparatedVariation S ξ)
    (K : ℝ → U →ₗ[ℂ] ℂ × E) (angle : S.G → U)
    (hint : Integrable angle S.μ) (mean : U) (hmean : (∫ g, angle g ∂S.μ) = mean)
    (h : ∀ g i, Tendsto (fun t =>
      test i (K t (angle g)) - test i (ξ, S.act g (P.D t))) atTop (𝓝 0))
    (c : FinitePart) :
    ∃ y : Y, ∀ l : (ℂ × E) →ₗ[ℂ] ℂ,
      c.value (fun t => l (K t mean)) = l (ξ, S.variation y) := by
  letI := FiniteDimensional.complete ℂ U
  letI := FiniteDimensional.complete ℂ E
  obtain ⟨x,hx⟩ := common_finite_part c P.D
  obtain ⟨y,hy⟩ := P.common c
  refine ⟨y,fun l => ?_⟩
  let a := l.comp (LinearMap.inr ℂ ℂ E)
  let B := (radialReading c K l).toContinuousLinearMap
  have e (g : S.G) : B (angle g) = l (ξ,0) + a (S.act g x) :=
    (oriented_agreement test detect c P.D K (angle g) g (h g) x hx l).trans
      (charge_coordinates _ l _)
  have ha : Integrable (fun g => a (S.act g x)) S.μ :=
    a.toContinuousLinearMap.integrable_comp (S.hint x)
  have hp : a (S.project x) = a (S.variation y) :=
    (hx (a.comp S.project)).symm.trans (hy a)
  change B mean = _
  rw [← hmean,← B.integral_comp_comm hint]
  simp_rw [e]
  rw [integral_add (integrable_const _) ha,integral_const,show S.μ.real univ = 1 by simp,one_smul]
  change l (ξ,0) + (∫ g, a.toContinuousLinearMap (S.act g x) ∂S.μ) = _
  rw [a.toContinuousLinearMap.integral_comp_comm (S.hint x)]
  exact (congrArg (l (ξ,0) + ·) hp).trans (charge_coordinates ξ l _).symm

#print axioms XuGap.NativeSchwartz.charge_coordinates
#print axioms XuGap.NativeSchwartz.mean_before_sectors
end XuGap.NativeSchwartz
