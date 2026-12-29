import CommonRing.HaarSign
import CommonRing.NoEscape

/-! A one-sided estimate at each fixed orientation suffices. Its starting radius may depend arbitrarily on the orientation. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2200000

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}

theorem rotation_minimum (m : E →ₗ[ℂ] ℂ) (D : ℝ → E)
    (h : ∀ g : S.G, ∀ᶠ t in atTop, (m (S.project (D t))).re < (m (S.act g (D t))).re) :
    False := by
  letI := FiniteDimensional.trans ℝ ℂ E
  letI := FiniteDimensional.complete ℂ E
  let M := Complex.reCLM.toLinearMap.comp (m.restrictScalars ℝ)
  let L (g : S.G) := M.comp ((S.act g).restrictScalars ℝ)
  let R (g : S.G) := L g - M.comp (S.project.restrictScalars ℝ)
  refine no_escape R ?_ D (fun g => (h g).mono fun t ht => sub_pos.mpr ht)
  intro x hx
  have i : Integrable (fun g => m (S.act g x)) S.μ :=
    m.toContinuousLinearMap.integrable_comp (S.hint x)
  have iz : ∫ g, R g x ∂S.μ = 0 := by
    change ∫ g, RCLike.re (m (S.act g x)) - (m (S.project x)).re ∂S.μ = 0
    rw [integral_sub i.re (integrable_const _),integral_re i,integral_const,
      show S.μ.real univ = 1 by simp,one_smul]
    have eq : (∫ g, m (S.act g x) ∂S.μ) = m (S.project x) :=
      m.toContinuousLinearMap.integral_comp_comm (S.hint x)
    rw [eq,RCLike.re_to_complex,sub_self]
  have hz : ∀ᵐ g ∂S.μ, R g x = 0 :=
    (integral_eq_zero_iff_of_nonneg hx (i.re.sub (integrable_const (m (S.project x)).re))).mp iz
  refine translates_zero S.μ L (fun k => S.act k x - S.project x) _ hz ?_
  intro g k
  change M (S.act g (S.act k x - S.project x)) = M (S.act (g*k) x) - M (S.project x)
  have hp : S.act g (S.project x) = S.project x :=
    common_rotation_fixed S.μ S.act S.hint x g
  rw [map_sub,hp,map_sub,map_mul,Module.End.mul_apply]

theorem ray_bound (P : SeparatedVariation S ξ) (m : E →ₗ[ℂ] ℂ)
    (ward : ∀ y, m (S.variation y) = 0) (b : ℝ)
    (low : ∀ g, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in atTop, b ≤ (ξ + m (S.act g (P.D t))).re + ε) :
    b ≤ ξ.re := by
  by_contra! hd
  let ε := (b-ξ.re)/3
  have he : 0 < ε := by unfold ε; linarith
  have hp : Tendsto (fun t => (m (S.project (P.D t))).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp (projected_ward P m ward)
  apply rotation_minimum (S := S) m P.D
  intro g
  filter_upwards [hp.eventually (gt_mem_nhds he),low g ε he] with t ht hb
  rw [Complex.add_re] at hb
  unfold ε at *
  linarith

#print axioms XuGap.NativeSchwartz.rotation_minimum
#print axioms XuGap.NativeSchwartz.ray_bound
end XuGap.NativeSchwartz
