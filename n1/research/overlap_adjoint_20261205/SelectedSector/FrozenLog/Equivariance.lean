import FrozenLog.Exact

/-! For all group inputs the frozen coordinate transforms by the actual adjoint rotation, and inversion negates it. The proof uses the same sheet on both sides. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}
variable (p : Profile)
open Matrix NormedSpace
variable (g : SU2)
variable {U V : SU2}

variable (hc : 0 < c) (ht : 0 < t) (small : 2*(c*t) ≤ inner)

theorem log_turn (h : chord U ≤ 2*sheet) :
    logarithm (fundamental (g*U*g⁻¹)) = (rot g).mulVec (logarithm (fundamental U)) := by
  have q := decode ((invariant g _).le.trans (on_sheet h).2)
  rwa [link_turn,(on_sheet h).1] at q

theorem log_flip (h : chord U ≤ 2*sheet) :
    logarithm (fundamental U⁻¹) = -logarithm (fundamental U) := by
  have q := decode (a := -logarithm (fundamental U)) ((square_neg _).le.trans (on_sheet h).2)
  rwa [link_flip,(on_sheet h).1] at q

theorem turn (c t : ℝ) (U : SU2) :
    frozen p c t (fundamental (g*U*g⁻¹)) = (rot g).mulVec (frozen p c t (fundamental U)) := by
  rcases le_total (2*sheet) (chord U) with h|h
  · rw [outside p (by rw [AxialCopies.conjugate]; exact h),outside p h,mulVec_zero]
  rw [frozen,frozen,gate_group,gate_group,AxialCopies.conjugate,log_turn g h,
    radial_turn,mulVec_smul]

theorem flip (c t : ℝ) (U : SU2) :
    frozen p c t (fundamental U⁻¹) = -frozen p c t (fundamental U) := by
  rcases le_total (2*sheet) (chord U) with h|h
  · rw [outside p (by rw [AxialCopies.flip_chord]; exact h),outside p h,neg_zero]
  rw [frozen,frozen,gate_group,gate_group,AxialCopies.flip_chord,log_flip h,radial_flip,smul_neg]

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.log_turn
#print axioms XuGap.FrozenLog.log_flip
#print axioms XuGap.FrozenLog.turn
#print axioms XuGap.FrozenLog.flip
