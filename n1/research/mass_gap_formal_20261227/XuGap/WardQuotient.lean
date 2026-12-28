import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# A uniform complement for neutral scalar fields

Only the scalar subspace has to be exact. The variation of an
arbitrary primitive need not land in the scalar subspace.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

def WardExact (i : V →ₗ[ℂ] E) (q : V →ₗ[ℂ] W) (d : Y →ₗ[ℂ] E) : Prop :=
  ∀ x, q x = 0 → ∃ y, d y = i x

variable {i : V →ₗ[ℂ] E} {q : V →ₗ[ℂ] W} {d : Y →ₗ[ℂ] E}

theorem WardExact.complement [FiniteDimensional ℂ W] (h : WardExact i q d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ∃ y, ‖i x - d y‖ ≤ K * ‖q x‖ := by
  obtain ⟨s,hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  let T : LinearMap.range q →L[ℂ] E := (i.comp s).toContinuousLinearMap
  refine ⟨‖T‖,T.opNorm_nonneg,fun x => ?_⟩
  let u := q.rangeRestrict x
  have hu : q (s u) = q x := congrArg Subtype.val (show q.rangeRestrict (s u) = u by
    exact LinearMap.congr_fun hs u)
  obtain ⟨y,hy⟩ := h (x-s u) (by rw [map_sub,hu,sub_self])
  refine ⟨y,?_⟩
  rw [hy,map_sub,sub_sub_cancel]
  exact T.le_opNorm u

theorem ward_detector_bound [FiniteDimensional ℂ D] (a : W →L[ℂ] D)
    (h : Function.Injective a) :
    ∃ K : ℝ, 0 < K ∧ ∀ y, ‖y‖ ≤ K * ‖a y‖ := by
  obtain ⟨b,k⟩ := a.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let B : D →L[ℂ] W := b.toContinuousLinearMap
  refine ⟨‖B‖+1,by positivity,fun y => ?_⟩
  have e : B (a y) = y := LinearMap.congr_fun k y
  exact (congrArg norm e).symm.le.trans ((B.le_opNorm (a y)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

#print axioms XuGap.WardExact.complement
#print axioms XuGap.ward_detector_bound
end XuGap
