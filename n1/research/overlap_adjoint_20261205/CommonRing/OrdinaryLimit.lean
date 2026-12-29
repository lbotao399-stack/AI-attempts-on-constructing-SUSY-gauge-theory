import CommonRing.CommonTable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Agreement of every extension of the ordinary limit forces an actual
limit. Apply it only after killing the image of the odd differential. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1600000

theorem part_converges {f : ℝ → ℂ} {z : ℂ} (h : ∀ c : FinitePart, c.value f = z) :
    Tendsto f atTop (𝓝 z) := by
  obtain ⟨c⟩ := FinitePart.exists_extension
  have hm : f ∈ convergentScalars := by
    rw [← Submodule.Quotient.mk_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    let d : FinitePart := {
      value := c.value + l.comp convergentScalars.mkQ
      limit := by
        intro g w hg
        rw [LinearMap.add_apply,LinearMap.comp_apply,Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr (show g ∈ convergentScalars from ⟨w,hg⟩),
          map_zero,add_zero,c.limit hg] }
    have e := h d
    change c.value f + l (Submodule.Quotient.mk f) = z at e
    rw [h c] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  obtain ⟨w,hw⟩ := hm
  rwa [← h c,c.limit hw]

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}
attribute [local instance] CommonPairTable.ug CommonPairTable.um CommonPairTable.uf
variable {P : SeparatedVariation S ξ} (T : CommonPairTable P)

theorem CommonPairTable.limit (l : ℂ × E →ₗ[ℂ] ℂ)
    (closed : ∀ y, l (0,S.variation y) = 0) :
    Tendsto (fun t => l (∑ j, T.a j t • T.op j T.mean)) atTop (𝓝 (l (ξ,0))) := by
  apply part_converges
  intro c
  obtain ⟨y,hy⟩ := T.primitive c
  rw [hy,charge_coordinates]
  exact add_eq_left.mpr (closed y)

#print axioms XuGap.NativeSchwartz.part_converges
#print axioms XuGap.NativeSchwartz.CommonPairTable.limit
end XuGap.NativeSchwartz
