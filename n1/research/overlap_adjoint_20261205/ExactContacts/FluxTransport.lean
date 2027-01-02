import ExactContacts.FluxCenter
import ExactContacts.GaugeAction

/-! # Translation on the original, unabsorbed links preserves product Haar -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

open LatticeDag.Periodic (step seamLink_eq)

def adjust (d : Fin 4 → ℤ) : Config n ≃ᵐ Config n :=
  MeasurableEquiv.piCongrRight fun l : Link n =>
    (MeasurableEquiv.mulLeft (signLink (sheet d l.1 l.2))).trans
      (MeasurableEquiv.mulRight (step (shiftSite d l.1) l.2 * (step l.1 l.2)⁻¹))

theorem adjust_haar (d : Fin 4 → ℤ) :
    MeasurePreserving (adjust d) (linkMeasure n) (linkMeasure n) := by
  refine measurePreserving_pi (α:=fun _ : Link n => SU2) (β:=fun _ => SU2)
    (fun _ => gaugeHaar) (fun _ => gaugeHaar)
    (f:=fun l u => signLink (sheet d l.1 l.2) * u *
      (step (shiftSite d l.1) l.2 * (step l.1 l.2)⁻¹)) fun l => ?_
  exact (measurePreserving_mul_right gaugeHaar _).comp
    (measurePreserving_mul_left gaugeHaar _)

def move (d : Fin 4 → ℤ) (A : Config n) : Config n :=
  adjust d ((LatticeMove.translate d).cfg A)

theorem integral_move (d : Fin 4 → ℤ) (F : Config n → ℂ) :
    (∫ A, F (move d A) ∂linkMeasure n) = ∫ A, F A ∂linkMeasure n :=
  ((LatticeMove.translate d).integral_cfg (fun A => F (adjust d A))).trans ((adjust_haar d).integral_comp' (g:=F))

theorem move_seam (d : Fin 4 → ℤ) (A : Config n) (x : Site n) (i : Fin 4) :
    Magnetic.seamLink (move d A) x i =
      signLink (sheet d x i) * Magnetic.seamLink A (shiftSite d x) i := by
  rw [seamLink_eq,seamLink_eq]
  change signLink _ * A (shiftSite d x,i) * (step (shiftSite d x) i * (step x i)⁻¹) * step x i = _
  group

theorem move_link (d : Fin 4 → ℤ) (A : Config n) (x : Site n) (i : Fin 4) :
    unitaryLink (seam (move d A) (x,i)) =
      centralMinus ^ sheet d x i * unitaryLink (seam A (shiftSite d x,i)) := by
  rw [seam_eq,seam_eq,move_seam,unitary_product,unit_sign]

end ExactContacts.FluxShift
