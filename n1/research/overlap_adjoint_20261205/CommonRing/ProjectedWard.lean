import CommonRing.SeparatedVariation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Use the full family of rotated charge tests on the finite common source space. The neutral periodic error has an ordinary limit. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}

theorem projected_ward (P : SeparatedVariation S ξ) (m : E →ₗ[ℂ] ℂ)
    (ward : ∀ y, m (S.variation y) = 0) :
    Tendsto (fun t => m (S.project (P.D t))) atTop (𝓝 0) := by
  let L (z : S.G × S.I) := ((S.test z.2).comp S.q).comp (S.act z.1)
  let K := m.comp S.project
  have h : (⨅ z, LinearMap.ker (L z)) ≤ LinearMap.ker K := by
    intro x hx
    let u : S.N := ⟨S.project x, S.neutral _ (common_rotation_fixed S.μ S.act S.hint x)⟩
    have hz : S.q u = 0 := by
      apply S.detect
      intro i
      have h0 (g : S.G) : S.test i (S.q (S.act g x)) = 0 :=
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx (g,i))
      let T := ((S.test i).comp S.q).toContinuousLinearMap
      letI := FiniteDimensional.complete ℂ E
      change T (∫ g, S.act g x ∂S.μ) = 0
      rw [← T.integral_comp_comm (S.hint x)]
      change (∫ g, S.test i (S.q (S.act g x)) ∂S.μ) = 0
      simp [h0]
    have hb : u ∈ LinearMap.range S.b := by
      rw [S.exactness P.square,LinearMap.mem_ker]
      exact hz
    obtain ⟨y,hy⟩ := hb
    change m (S.N.subtype u) = 0
    rw [← hy]
    exact ward y
  have concl (l : E →ₗ[ℂ] ℂ) (hl : l ∈ Submodule.span ℂ (range L)) :
      Tendsto (fun t => l (P.D t)) atTop (𝓝 0) := by
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨⟨g,i⟩,rfl⟩ := hl
      exact P.closed g i
    | zero => exact tendsto_const_nhds
    | add l r _ _ a b => simpa only [LinearMap.add_apply,add_zero] using a.add b
    | smul z l _ a => simpa only [LinearMap.smul_apply,smul_zero] using a.const_smul z
  exact concl K (FiniteDimensional.mem_span_of_iInf_ker_le_ker h)

#print axioms XuGap.NativeSchwartz.projected_ward
end XuGap.NativeSchwartz
