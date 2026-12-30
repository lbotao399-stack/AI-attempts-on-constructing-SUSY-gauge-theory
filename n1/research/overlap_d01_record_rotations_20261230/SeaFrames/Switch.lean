import SeaFrames.Rebase

/-! The reported coordinate has exactly two allowed values on the whole space. Its arbitrary tie convention disappears under the original integral. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

def signTag (p : Walk x y) (a b : Fin 3) (P : Field s × ℝ) : ℂ :=
  if entry p a b P.1 < 0 then -1 else 1

theorem tag_range (P : Field s × ℝ) : signTag p a b P = -1 ∨ signTag p a b P = 1 := by
  unfold signTag
  split <;> simp

theorem tag_meas : Measurable (signTag (s := s) p a b) :=
  Measurable.ite (measurableSet_lt ((entry_meas p a b).comp measurable_fst) measurable_const)
    measurable_const measurable_const

theorem tag_norm (P : Field s × ℝ) : ‖signTag p a b P‖ = 1 := by
  rcases tag_range p a b P with h|h <;> simp [h]

theorem tag_flag {U : Field s} (h : entry p a b U ≠ 0) (c : ℝ) :
    signTag (s := s) p a b (U,c) * star (flag p a b U) = 1 := by
  rcases lt_or_gt_of_ne h with d|d
  · simp [signTag,flag,arrow,d]
  · simp [signTag,flag,arrow,d,not_lt.mpr d.le]

include hs in
theorem switch_value (hne : x ≠ y) (f w : Family s) (q : Spectator s) :
    value s f (pairedFamily s (reroot p a b w)) (fun P => signTag p a b P * q P) =
      value s f (pairedFamily s w) q := by
  unfold value
  apply congrArg (· / (s.Z.re : ℂ))
  apply integral_congr_ae
  filter_upwards [entry_ae p a hne b] with U hu
  refine Finset.sum_congr rfl fun c _ => ?_
  change signTag (s := s) p a b (U,c) * q (U,c) *
    chargeAt s f (pairedFamily s (reroot p a b w)) U c = q (U,c) * _
  rw [reroot_charge hs, mul_comm (signTag _ _ _ _), mul_assoc, ← mul_assoc (signTag _ _ _ _),
    tag_flag p a b hu, one_mul]

include hs in
theorem switch_tv (hne : x ≠ y) (f w : Family s) :
    readTV s f (pairedFamily s (reroot p a b w)) = readTV s f (pairedFamily s w) := by
  unfold readTV
  apply congrArg (· / s.Z.re)
  apply integral_congr_ae
  filter_upwards [flag_ae p a hne b] with U hu
  rw [← charge_density hs, ← charge_density hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [reroot_charge hs]
  rcases hu with h|h <;> simp [h]

#print axioms XuGap.SeaFrames.signTag
#print axioms XuGap.SeaFrames.tag_range
#print axioms XuGap.SeaFrames.tag_meas
#print axioms XuGap.SeaFrames.tag_norm
#print axioms XuGap.SeaFrames.tag_flag
#print axioms XuGap.SeaFrames.switch_value
#print axioms XuGap.SeaFrames.switch_tv

end XuGap.SeaFrames
