import ExactContacts.NativeGauge
import LatticeMove.HaarFlip

/-!
# The gauge action in the original integration coordinates
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (g : Site n → SU2) (A : Config n)
open LatticeDag.Periodic (seamLink_eq)

def gaugeMove (g : Site n → SU2) (A : Config n) : Config n :=
  fun l => g l.1 * A l * (LatticeDag.Periodic.step l.1 l.2 * (g (advance l.1 l.2))⁻¹ * (LatticeDag.Periodic.step l.1 l.2)⁻¹)

theorem gauge_move_one : gaugeMove 1 A = A := by
  ext1 l
  simp [gaugeMove]

theorem gauge_move_mul (h : Site n → SU2) :
    gaugeMove (g*h) A = gaugeMove g (gaugeMove h A) := by
  ext1 l
  simp only [gaugeMove,Pi.mul_apply]
  group

theorem gauge_move_continuous :
    Continuous (fun z : (Site n → SU2) × Config n => gaugeMove z.1 z.2) := by
  unfold gaugeMove
  fun_prop

def gaugeEquiv : Config n ≃ᵐ Config n :=
  MeasurableEquiv.piCongrRight fun l : Link n => (MeasurableEquiv.mulLeft (g l.1)).trans
    (MeasurableEquiv.mulRight (LatticeDag.Periodic.step l.1 l.2 * (g (advance l.1 l.2))⁻¹ * (LatticeDag.Periodic.step l.1 l.2)⁻¹))

theorem gaugeEquiv_apply : gaugeEquiv g A = gaugeMove g A := rfl

theorem gauge_move_preserving :
    MeasurePreserving (gaugeEquiv g) (linkMeasure n) (linkMeasure n) := by
  refine measurePreserving_pi (α:=fun _ : Link n => SU2) (β:=fun _ => SU2)
    (fun _ => gaugeHaar) (fun _ => gaugeHaar)
    (f:=fun l u => g l.1 * u * (LatticeDag.Periodic.step l.1 l.2 *
      (g (advance l.1 l.2))⁻¹ * (LatticeDag.Periodic.step l.1 l.2)⁻¹)) fun l => ?_
  exact (measurePreserving_mul_right gaugeHaar (LatticeDag.Periodic.step l.1 l.2 *
    (g (advance l.1 l.2))⁻¹ * (LatticeDag.Periodic.step l.1 l.2)⁻¹)).comp
    (measurePreserving_mul_left gaugeHaar (g l.1))

theorem seam_move (x : Site n) (i : Fin 4) :
    Magnetic.seamLink (gaugeMove g A) x i =
      g x * Magnetic.seamLink A x i * (g (advance x i))⁻¹ := by
  simp only [seamLink_eq,gaugeMove]
  group

open LatticeMove (plaq plaquette_eq weight_conj)

theorem seam_plaq (x : Site n) (i j : Fin 4) :
    plaq (seam (gaugeMove g A)) x i j = g x * plaq (seam A) x i j * (g x)⁻¹ := by
  simp only [plaq,seam_eq,seam_move,XuGap.ActualMicroscopicRowsU01.advance_comm x i j]
  group

end ExactContacts.Marked
