import CteClaim
import HcvEnd

/-!
# Transport of scalar analyticity using a unitary intertwiner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H} {U : E4 → H ≃ₗᵢ[ℂ] H}

theorem continuation (p : OsReflection.Translations P U) (J : H ≃ₗᵢ[ℂ] T.H)
    (tr : ∀ x v, J (U x v) = T.U.trans x (J v)) :
    Continuation T (transported (T := T) P J) := by
  refine ⟨fun t _ v => ?_, fun v => ?_, univ, dense_univ, fun w _ v _ => ?_⟩
  · change ‖J (P t.toNNReal (J.symm v))‖ ≤ ‖v‖
    rw [J.norm_map]
    exact (contract p.heat _ _).trans_eq (J.symm.norm_map v)
  · have h := ((J.continuous.comp (p.heat.strong (J.symm v))).comp
      continuous_real_toNNReal).tendsto (0 : ℝ)
    change Tendsto (fun t : ℝ => J (P t.toNNReal (J.symm v))) _ _
    simpa [Function.comp_def,p.heat.zero] using
      h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · apply (analytic_time p.heat p.realTime (J.symm w) (J.symm v)).congr
    intro z _
    change ⟪w,J (P z.im.toNNReal (J.symm (T.U.trans (z.re • axis) v)))⟫_ℂ = _
    have h := tr (z.re • axis) (J.symm v)
    rw [J.apply_symm_apply] at h
    rw [← h, J.symm_apply_apply]
    exact (show ⟪w,J (P z.im.toNNReal (U (z.re • axis) (J.symm v)))⟫_ℂ = _ from by
      simpa only [J.apply_symm_apply] using J.inner_map_map (J.symm w)
        (P z.im.toNNReal (U (z.re • axis) (J.symm v))))

#print axioms CommonTime.continuation
end CommonTime
