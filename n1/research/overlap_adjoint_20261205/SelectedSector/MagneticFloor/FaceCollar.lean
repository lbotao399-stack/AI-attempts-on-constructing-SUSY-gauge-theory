import SelectedSector.FaceSquares
import XuGap.ActualU1GaugeContinuityU01

/-! Translate the two factors of the original Haar collar together.
The same translated bump occurs on both half-fields. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

theorem collar_pair (u w : SU2) :
    collar (star (fundamental u)*fundamental w) =
      ∫ v, cutoffBump (star (fundamental u)*fundamental v) *
        cutoffBump (star (fundamental w)*fundamental v) ∂gaugeHaar := by
  unfold collar
  rw [← integral_mul_left_eq_self
    (fun v => cutoffBump (fundamental v) * cutoffBump
      (star (star (fundamental u)*fundamental w)*fundamental v)) u⁻¹]
  simp only [fund_mul,fund_inv,star_mul,star_star,mul_assoc,← mul_assoc (fundamental u)
    (star (fundamental u)),fund_unitaryR,one_mul]

def collarPair (u : C(X, SU2)) : C(X × X, ℝ) :=
  ⟨fun p => collar (star (fundamental (u p.1))*fundamental (u p.2)),
    collar_continuous.comp (((fundamental_continuous.comp (u.continuous.comp continuous_fst)).matrix_conjTranspose).mul
      (fundamental_continuous.comp (u.continuous.comp continuous_snd)))⟩

theorem collar_gram (u : C(X, SU2)) : collarPair u ∈ closure (faceSquares X) := by
  let a : C(SU2 × X, ℝ) := ⟨fun p => cutoffBump (star (fundamental (u p.2))*fundamental p.1),
    cutoffBump_continuous.comp (((fundamental_continuous.comp (u.continuous.comp continuous_snd)).matrix_conjTranspose).mul
      (fundamental_continuous.comp continuous_fst))⟩
  let h : C(SU2 × (X × X), ℝ) :=
    ⟨fun p => a (p.1,p.2.1) * a (p.1,p.2.2),by fun_prop⟩
  have hi : Integrable h.curry gaugeHaar :=
    h.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : collarPair u = ∫ v, h.curry v ∂gaugeHaar := by
    ext p
    rw [ContinuousMap.integral_apply hi]
    exact collar_pair (u p.1) (u p.2)
  rw [he]
  refine (face_convex X).integral_mem isClosed_closure (Eventually.of_forall fun v => ?_) hi
  exact subset_closure (face_square (a.curry v))

#print axioms XuGap.SelectedSector.collar_pair
#print axioms XuGap.SelectedSector.collarPair
#print axioms XuGap.SelectedSector.collar_gram
end XuGap.SelectedSector
